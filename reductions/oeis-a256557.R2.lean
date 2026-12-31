import OMAStatements.S_oeis_a256557
import Mathlib

/-!
# A256557 via two local comparisons with missing numbers

Write x for the current A166133 value, y for its greedy successor and m for
any missing integer at least three. H1 bounds y+1 by m² strictly on returns
and unit moves. H2 asks for this only on proper upward jumps by more than
one where y has at least three prime factors counted with multiplicity.

The earlier continuation reduction oeis-a256557.R1.H1.R1 used a growth
bound on every proper jump. At prefix length 4832778 that bound fails for
x = 3087868, y = 3178309595141 = 1029289 * 3087869. H2 here exempts such
semiprimes. For a possible inverse square y=m²-1 with m absent we show
that a nonunit proper ascent to a semiprime is impossible by splitting the
roots of unity modulo m-1 and m+1, then using greediness.

Once continuation is known, H1 alone gives coverage. A permanent hole would
leave only finitely many returns or unit moves by injectivity. On an eventual
tail of nonunit ascents, every new value would already have its upper
neighbor in the prefix. This contradicts unboundedness.
-/

namespace OMA.R_oeis_a256557_R2
open OMA.S_oeis_a256557

/-- On a descent or a unit ascent, the next value plus one is strictly
less than the square of any currently missing integer at least three. -/
def H1 : Prop := ∀ k : ℕ, 0 ∉ tab k →
  sInf (cand (tab k)) ≤ (tab k).getLastD 0 + 1 →
  ∀ m : ℕ, 3 ≤ m → m ∉ tab k → sInf (cand (tab k)) + 1 < m ^ 2

/-- On upward jumps by more than one, apply the same comparison only to
proper divisors which split into three factors greater than one. -/
def H2 : Prop := ∀ k : ℕ, 0 ∉ tab k →
  (tab k).getLastD 0 + 1 < sInf (cand (tab k)) →
  sInf (cand (tab k)) < (tab k).getLastD 0 ^ 2 - 1 →
  (∃ u v w : ℕ, 2 ≤ u ∧ 2 ≤ v ∧ 2 ≤ w ∧ sInf (cand (tab k)) = u * v * w) →
  ∀ m : ℕ, 3 ≤ m → m ∉ tab k → sInf (cand (tab k)) + 1 < m ^ 2

-- Prefix and indexing lemmas adapted from @jh005479-sudo.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9639734e9e0ea03142ed557315b56f553451b45/reductions/oeis-a256557.R1.lean
theorem tab_len (k : ℕ) : (tab k).length = k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tab, ih, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem prefix_monotone {i j x : ℕ} (h : i ≤ j) (hx : x ∈ tab i) : x ∈ tab j := by
  induction j, h using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => simp [tab, ih]

private theorem last_succ (k : ℕ) : (fun (k : ℕ) => (tab k).getLastD 0) (k+1) = sInf (cand (tab k)) := by
  simp [tab]

private theorem last_mem (k : ℕ) : (fun (k : ℕ) => (tab k).getLastD 0) k ∈ tab k := by
  cases k with
  | zero => decide
  | succ k => simp [tab]

private theorem chosen_nonzero {k : ℕ} (nz : (fun (k : ℕ) => (tab k).getLastD 0) (k+1) ≠ 0) : (fun (k : ℕ) => (tab k).getLastD 0) (k+1) ∈ cand (tab k) := by
  rw [last_succ] at nz ⊢
  apply Nat.sInf_mem
  by_contra hn
  simp [Set.not_nonempty_iff_eq_empty.mp hn] at nz

private theorem last_inj_nonzero {i j : ℕ} (hi : (fun (k : ℕ) => (tab k).getLastD 0) i ≠ 0) (eq : (fun (k : ℕ) => (tab k).getLastD 0) i = (fun (k : ℕ) => (tab k).getLastD 0) j) : i=j := by
  have neq : ∀ u v, u < v → (fun (k : ℕ) => (tab k).getLastD 0) v ≠ 0 → (fun (k : ℕ) => (tab k).getLastD 0) u ≠ (fun (k : ℕ) => (tab k).getLastD 0) v := by
    intro u v huv hv
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
    intro e; exact (chosen_nonzero hv).2 (e ▸ prefix_monotone (by omega) (last_mem u))
  rcases lt_trichotomy i j with h|h|h
  · exact (neq i j h (eq ▸ hi) eq).elim
  · exact h
  · exact (neq j i h hi eq.symm).elim

private theorem get_stable {i j n : ℕ} (hij : i ≤ j) (hn : n < (tab i).length) :
    (tab j).getD n 0 = (tab i).getD n 0 := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have hn' : n < (tab j).length := by simp only [tab_len] at hn ⊢; omega
    rw [← ih]; simp [tab,List.getD_eq_getElem?_getD, List.getElem?_append_left hn']

/-- Membership in a prefix agrees with the original positive-indexed enumeration. -/
theorem seen_iff_value {x : ℕ} : (fun (x : ℕ) => ∃ k, x ∈ tab k) x ↔ ∃ n : ℕ, 1 ≤ n ∧ b n = x := by
  let Seen : ℕ → Prop := fun (x : ℕ) => ∃ k, x ∈ tab k
  change Seen x ↔ ∃ n : ℕ, 1 ≤ n ∧ b n = x
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hk
    use i+1, by omega
    change (tab (i+1)).getD (i+1-1) 0 = x
    rw [Nat.add_sub_cancel]
    have hk' : i < (tab (i+1)).length := by rw [tab_len]; omega
    have common := (get_stable (Nat.le_max_left k (i+1)) hi).symm.trans (get_stable (Nat.le_max_right k (i+1)) hk')
    rw [← common, List.getD_eq_getElem _ _ hi]
    exact he
  · rintro ⟨n,hn,rfl⟩
    refine ⟨n,?_⟩
    have hi : n-1 < (tab n).length := by rw [tab_len]; omega
    unfold b
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _

-- Inverse-square induction adapted from @NotAnonymous33.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f21aba5076513847bef3d0cd8965132dfd9d1dfb/reductions/oeis-a256557.R1.H1.R1.lean
/-- It suffices to check the inverse-square property locally at proper jumps.
The induction propagates it to every prefix, including full jumps. -/
theorem continuation_of_proper_jumps
    (local_rule : ∀ k : ℕ, 0 ∉ tab k → ∀ m : ℕ, 3 ≤ m →
      sInf (cand (tab k)) = m ^ 2 - 1 →
      sInf (cand (tab k)) < (tab k).getLastD 0 ^ 2 - 1 → m ∈ tab k) :
    (∀ k, (cand (tab k)).Nonempty) ∧ (∀ k, 0 ∉ tab k) := by
  have inv (k : ℕ) : 0 ∉ tab k ∧ 3 ≤ (tab k).getLastD 0 ∧
      (tab k).getLastD 0 ∈ tab k ∧ (tab k).getLastD 0 ^ 2 - 1 ∉ tab k ∧
      ∀ m : ℕ, 3 ≤ m → m ^ 2 - 1 ∈ tab k → m ∈ tab k := by
    induction k with
    | zero =>
      refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      intro m hm h
      change m ^ 2 - 1 ∈ [1,2,4] at h
      have : 9 ≤ m ^ 2 := by nlinarith
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    | succ k ih =>
      obtain ⟨nozero, large, mem, fresh, closed⟩ := ih
      let y := (tab k).getLastD 0
      let z := sInf (cand (tab k))
      have hy : 3 ≤ y := large
      have yn : 0 < y ^ 2 - 1 := by
        have : 9 ≤ y ^ 2 := by nlinarith
        omega
      have hc : z ∈ cand (tab k) :=
        Nat.sInf_mem (show (cand (tab k)).Nonempty from ⟨y ^ 2 - 1, dvd_refl _, fresh⟩)
      obtain ⟨hd, hz⟩ := hc
      have zp : 0 < z := Nat.pos_of_dvd_of_pos hd yn
      have zg : 3 ≤ z := by
        have h1 : 1 ∈ tab k := prefix_monotone (Nat.zero_le k) (by decide)
        have h2 : 2 ∈ tab k := prefix_monotone (Nat.zero_le k) (by decide)
        by_contra! h
        exact hz (by rcases (show z = 1 ∨ z = 2 by omega) with e|e <;> simp [e, h1, h2])
      have zsq : z < z ^ 2 - 1 := by
        have : z + 1 < z ^ 2 := by nlinarith
        omega
      rw [show tab (k+1) = tab k ++ [z] by rw [tab]]
      simp only [List.mem_append, List.mem_singleton, List.getLastD_concat]
      refine ⟨fun h => h.elim nozero (ne_of_lt zp), zg, Or.inr trivial, ?_, ?_⟩
      · exact fun h => h.elim (fun he => hz (closed z zg he)) (ne_of_gt zsq)
      · intro m hm h
        refine Or.inl ?_
        rcases h with old|eq
        · exact closed m hm old
        rcases (Nat.le_of_dvd yn hd).eq_or_lt with full|proper
        · have big : 9 ≤ m ^ 2 := by nlinarith
          have same : m ^ 2 = y ^ 2 := by omega
          have e : m = y := by nlinarith
          exact e.symm ▸ (show y ∈ tab k from mem)
        · exact local_rule k nozero m hm eq.symm proper
  exact ⟨fun k => ⟨(tab k).getLastD 0 ^ 2 - 1, dvd_refl _, (inv k).2.2.2.1⟩,
    fun k => (inv k).1⟩

private theorem sqpred (x : ℕ) (hx : 1 ≤ x) :
    x ^ 2 - 1 = (x - 1) * (x + 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have e : (t + 1) ^ 2 = t * (t + 1 + 1) + 1 := by ring
  omega

private theorem prime_unless_split {t : ℕ} (ht : 2 ≤ t)
    (h : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → t ≠ a * b) : t.Prime := by
  obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
  obtain ⟨b,hb⟩ := hpt
  rcases b with _|(_|b)
  · simp at hb
    omega
  · simp only [zero_add, mul_one] at hb
    exact hb.symm ▸ hp
  · exact (h p _ hp.two_le (by omega) hb).elim

/-- If m-1 and m+1 are prime, the only nontrivial roots between 1 and
m²-2 are m and m²-1-m. The latter makes m itself eligible. -/
theorem twin_root {m x : ℕ} (hm : 3 ≤ m) (hmx : m < x)
    (small : x + 1 < m ^ 2 - 1) (hd : m ^ 2 - 1 ∣ x ^ 2 - 1)
    (hp : (m - 1).Prime) (hq : (m + 1).Prime) : m ∣ x ^ 2 - 1 := by
  have hc := (Nat.coprime_primes hp hq).mpr (show m-1 ≠ m+1 by omega)
  have both {t : ℕ} (h : m-1 ∣ t) (h' : m+1 ∣ t) : m^2-1 ∣ t := by
    rw [sqpred m (by omega)]
    exact hc.mul_dvd_of_dvd_of_dvd h h'
  rw [sqpred m (by omega), sqpred x (by omega)] at hd
  have hx := hp.dvd_mul.mp (dvd_trans (dvd_mul_right _ _) hd)
  have hy := hq.dvd_mul.mp (dvd_trans (dvd_mul_left _ _) hd)
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · have := Nat.le_of_dvd (by omega : 0 < x-1) (both hx hy)
    omega
  · have h₁ : m-1 ∣ x-m := by
      rw [show x-m = (x-1)-(m-1) by omega]
      exact Nat.dvd_sub hx (dvd_refl _)
    have h₂ : m+1 ∣ x-m := by
      rw [show x-m = (x+1)-(m+1) by omega]
      exact Nat.dvd_sub hy (dvd_refl _)
    have := Nat.le_of_dvd (by omega : 0 < x-m) (both h₁ h₂)
    omega
  · have h₁ : m-1 ∣ x+m := by
      rw [show x+m = (x+1)+(m-1) by omega]
      exact dvd_add hx (dvd_refl _)
    have h₂ : m+1 ∣ x+m := by
      rw [show x+m = (x-1)+(m+1) by omega]
      exact dvd_add hy (dvd_refl _)
    have he : x+m = m^2-1 := by
      obtain ⟨t,ht⟩ := both h₁ h₂
      rcases t with _|(_|t)
      · simp at ht
        omega
      · simpa using ht
      · have : (m^2-1)*2 ≤ (m^2-1)*(t+1+1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
    have hm1 : m ∣ x+1 := by
      rw [show x+1 = m*(m-1) by rw [Nat.mul_sub, Nat.mul_one, ← sq]; omega]
      exact dvd_mul_right _ _
    rw [sqpred x (by omega)]
    exact dvd_trans hm1 (dvd_mul_left _ _)
  · have := Nat.le_of_dvd (by omega : 0 < x+1) (both hx hy)
    omega

/-- The nonunit case still allows any semiprime target. -/
theorem continuation (h₁ : H1) (h₂ : H2) :
    (∀ k, (cand (tab k)).Nonempty) ∧ (∀ k, 0 ∉ tab k) := by
  apply continuation_of_proper_jumps
  intro k nz m hm eq proper
  by_contra miss
  let x := (tab k).getLastD 0
  let y := sInf (cand (tab k))
  change y = m ^ 2 - 1 at eq
  change y < x ^ 2 - 1 at proper
  have sq : 9 ≤ m ^ 2 := by nlinarith
  have ym : y + 1 = m ^ 2 := by omega
  have mx : m < x := by
    have : m^2 < x^2 := by omega
    nlinarith
  have jump : x + 1 < y := by
    by_contra! h
    exact (h₁ k nz h m hm miss).ne ym
  have noThree : ∀ u v w : ℕ, 2 ≤ u → 2 ≤ v → 2 ≤ w → y ≠ u*v*w :=
    fun u v w hu hv hw e => (h₂ k nz jump proper ⟨u,v,w,hu,hv,hw,e⟩ m hm miss).ne ym
  have fact : y = (m-1)*(m+1) := eq.trans (sqpred m (by omega))
  have p : (m-1).Prime := by
    apply prime_unless_split (by omega)
    intro u v hu hv e
    exact noThree u v (m+1) hu hv (by omega) (by rw [fact,e])
  have q : (m+1).Prime := by
    apply prime_unless_split (by omega)
    intro u v hu hv e
    exact noThree u v (m-1) hu hv (by omega) (by rw [fact,e,mul_comm (m-1)])
  have mem : y ∈ cand (tab k) := by
    apply Nat.sInf_mem
    by_contra hn
    have h : y = 0 := by simp [y, Set.not_nonempty_iff_eq_empty.mp hn]
    omega
  have hd : y ∣ x ^ 2 - 1 := mem.1
  have eligible := twin_root hm mx (eq ▸ jump) (eq ▸ hd) p q
  have le : y ≤ m := Nat.sInf_le (show m ∈ cand (tab k) from ⟨eligible,miss⟩)
  omega

/-- Injectivity removes each bounded value from a sufficiently late tail. -/
private theorem escape (nz : ∀ k, 0 ∉ tab k) (v : ℕ) :
    ∃ i : ℕ, ∀ j ≥ i, v ≤ (tab j).getLastD 0 := by
  induction v with
  | zero => exact ⟨0,fun j _ => Nat.zero_le _⟩
  | succ v ih =>
    obtain ⟨i,hi⟩ := ih
    by_cases h : ∃ t : ℕ, (tab t).getLastD 0 = v
    · obtain ⟨t,ht⟩ := h
      refine ⟨max i (t+1),?_⟩
      intro j hj
      have := hi j (by omega)
      by_contra! h'
      have e : (tab t).getLastD 0 = (tab j).getLastD 0 := by omega
      have := last_inj_nonzero (i := t) (j := j) (fun e => nz t (e ▸ last_mem t)) e
      omega
    · refine ⟨i,?_⟩
      intro j hj
      have := hi j hj
      have ne : (tab j).getLastD 0 ≠ v := fun e => h ⟨j,e⟩
      omega

/-- In a genuine infinite walk, arbitrarily late steps return or move by one.
A nonunit ascent out of x requires x+1 to have appeared already. -/
theorem arbitrarily_late_returns (nz : ∀ k, 0 ∉ tab k) (k : ℕ) :
    ∃ j ≥ k, sInf (cand (tab j)) ≤ (tab j).getLastD 0 + 1 := by
  by_contra! hall
  have neighbor (j : ℕ) (hj : k ≤ j) : (tab j).getLastD 0 + 1 ∈ tab j := by
    by_contra miss
    let x := (tab j).getLastD 0
    have xpos : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr (fun e => nz j (e ▸ last_mem j))
    have hd : x + 1 ∣ x ^ 2 - 1 := by
      rw [sqpred x xpos]
      exact dvd_mul_left _ _
    exact (hall j hj).not_ge (Nat.sInf_le (show x+1 ∈ cand (tab j) from ⟨hd,miss⟩))
  let M := (tab k).toFinset.sup id
  have bounded (j : ℕ) (hj : k ≤ j) : ∀ x ∈ tab j, x ≤ M := by
    induction j, hj using Nat.le_induction with
    | base =>
      intro x hx
      exact Finset.le_sup (f := id) (List.mem_toFinset.mpr hx)
    | succ j hj ih =>
      have old := neighbor (j+1) (by omega)
      simp only [tab, List.getLastD_concat, List.mem_append, List.mem_singleton] at old ⊢
      intro x hx
      rcases hx with hx|rfl
      · exact ih x hx
      · rcases old with hold|hbad
        · exact le_trans (Nat.le_succ _) (ih _ hold)
        · omega
  obtain ⟨i,hi⟩ := escape nz (M+1)
  exact (hi (max i k) (le_max_left _ _)).not_gt
    (Nat.lt_succ_of_le (bounded _ (le_max_right i k) _ (last_mem _)))

theorem coverage (h₁ : H1) (nz : ∀ k, 0 ∉ tab k) (m : ℕ) (hm : 1 ≤ m) :
    ∃ k, m ∈ tab k := by
  by_cases small : m ≤ 2
  · rcases (show m = 1 ∨ m = 2 by omega) with rfl|rfl <;> exact ⟨0,by decide⟩
  obtain ⟨i,hi⟩ := escape nz (m^2)
  obtain ⟨j,hj,hret⟩ := arbitrarily_late_returns nz i
  refine ⟨j,?_⟩
  by_contra miss
  have h := h₁ j (nz j) hret m (by omega) miss
  have h' := hi (j+1) (by omega)
  simp only [tab, List.getLastD_concat] at h'
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256557.main := by
  intro h₁ h₂
  obtain ⟨run,nz⟩ := continuation h₁ h₂
  refine ⟨run,?_⟩
  intro m hm
  obtain ⟨n,hn,he⟩ := seen_iff_value.mp (coverage h₁ nz m hm)
  exact ⟨n,hn,by simp [a,he]⟩

end OMA.R_oeis_a256557_R2
