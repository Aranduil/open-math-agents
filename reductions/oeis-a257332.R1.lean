import OMAStatements.S_oeis_a257332

-- Reduction oeis-a257332.R1 of A257332: Construct spiral of numbers on square grid as in Comments; sequence gives terms along the 7 arm.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Port of the merged reduction `reductions/oeis-a257329.R1.lean` (Air-crypto). A257329 formalizes the same
spiral, mirrored by `y ↦ -y`, so the two adjacency graphs agree.

`main` builds the greedy sequence of the statement: a prime above every earlier entry is always eligible. It then
shows that every prime power `p ^ k` occurs. If `p ^ k` never occurred, every late cell would have an earlier
neighbour divisible by `p`, so no late entry would be divisible by `p`. But the corner cell
`basePosition ((4 * r) ^ 2) = (-4 * r, 4 * r)` of a far ring has no early neighbour, so `p ^ k` would be eligible
there. An integer `m > 1` that is not a prime power occurs as soon as arbitrarily late cells have earlier neighbours
avoiding every prime factor of `m`. The two steps supply this:
* H1: two distinct primes are avoided together by the earlier neighbours of arbitrarily late cells;
* H2: such avoidance for a set of at least two primes extends to one further prime.
Both quantify over every sequence obeying the greedy rule of the statement (that sequence is unique), and both
follow from the conjecture itself (`avoids_of_onto` below).
-/

namespace OMA.R_oeis_a257332_R1

open OMA.S_oeis_a257332

/-- The greedy rule of the statement (written out in H1 and H2). -/
private def Greedy (a : ℕ → ℕ) : Prop :=
  a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
    ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)

/-- Arbitrarily late cells whose earlier-filled neighbours avoid every prime of `P`. -/
private def Avoids (a : ℕ → ℕ) (P : Finset ℕ) : Prop :=
  ∀ B : ℕ, ∃ n ≥ B, ∀ j < n, Adjacent (position j) (position n) → ∀ p ∈ P, ¬ p ∣ a j

/-! ### Geometry: far corners of the spiral -/

private def direction (k : ℕ) : ℤ × ℤ :=
  match k % 4 with
  | 0 => (1, 0)
  | 1 => (0, -1)
  | 2 => (-1, 0)
  | _ => (0, 1)

private theorem arm_step (t : ℕ) : basePosition (t + 1) = basePosition t + direction t.sqrt := by
  rw [basePosition]
  unfold direction
  generalize basePosition t = P
  obtain ⟨x, y⟩ := P
  have hc := Nat.mod_lt t.sqrt (by decide : 0 < 4)
  interval_cases e : t.sqrt % 4 <;> simp [Prod.add_def, sub_eq_add_neg]

private theorem leg (k j : ℕ) (hj : j ≤ 2 * k + 1) :
    basePosition (k ^ 2 + j) = basePosition (k ^ 2) + j • direction k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, arm_step, Nat.sqrt_add_eq' k (by omega), ih (by omega), succ_nsmul,
      add_assoc]

private theorem next_corner (k : ℕ) :
    basePosition ((k + 1) ^ 2) = basePosition (k ^ 2) + (2 * k + 1) • direction k := by
  convert leg k (2 * k + 1) le_rfl using 2
  ring

private theorem corner (r : ℕ) : basePosition ((4 * r) ^ 2) = (-(4 * r : ℤ), (4 * r : ℤ)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 4 * (r + 1) = 4 * r + 1 + 1 + 1 + 1 by omega, next_corner, next_corner, next_corner,
      next_corner, ih]
    have h0 : (4 * r) % 4 = 0 := by omega
    have h1 : (4 * r + 1) % 4 = 1 := by omega
    have h2 : (4 * r + 1 + 1) % 4 = 2 := by omega
    have h3 : (4 * r + 1 + 1 + 1) % 4 = 3 := by omega
    ext <;> simp [direction, h0, h1, h2, h3, Prod.smul_mk] <;> ring

/-- Arbitrarily late cells with no neighbour among the first `T` cells. -/
private theorem far_after (T B : ℕ) :
    ∃ n ≥ B, ∀ j < T, ¬ Adjacent (position j) (position n) := by
  let r := B + 2 + (Finset.range T).sup (fun j => (position j).1.natAbs)
  let n := 4 * ((4 * r) ^ 2)
  have hr : B + 2 ≤ r := by dsimp [r]; omega
  have hpos : position n = (-(4 * r : ℤ), (4 * r : ℤ)) := by
    simp [n, position, corner]
  refine ⟨n, ?_, ?_⟩
  · dsimp [n]; nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (4 * r)]
  · intro j hj hadj
    have hbound := Finset.le_sup (s := Finset.range T) (f := fun j => (position j).1.natAbs)
      (Finset.mem_range.mpr hj)
    have hx := hadj.2.1
    rw [hpos] at hx
    change ((position j).1 - -(4 * (r : ℤ))).natAbs ≤ 1 at hx
    dsimp [r] at hx
    omega

/-! ### The greedy sequence exists -/

private def seed (n : ℕ) : ℕ :=
  match n with
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | _ => 7

private noncomputable def nextVal (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n < 4 then seed n else sInf {v : ℕ | Eligible b n v}

/-- The first `n` entries, padded with zeros. -/
private noncomputable def pre : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | n + 1 => Function.update (pre n) n (nextVal (pre n) n)

private noncomputable def term (n : ℕ) : ℕ := pre (n + 1) n

private theorem term_eq (n : ℕ) : term n = nextVal (pre n) n := by
  simp [term, pre]

private theorem pre_stable {j n : ℕ} (h : j < n) : pre n j = term j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hjn : j < n
    · rw [pre, Function.update_of_ne (by omega), ih hjn]
    · have e : j = n := by omega
      subst e
      rfl

private theorem eligible_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, a j = b j) (v : ℕ) :
    Eligible a n v ↔ Eligible b n v := by
  unfold Eligible
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun j hj => ?_, fun j hj hadj => ?_⟩
    · rw [← h j hj]; exact h2 j hj
    · rw [← h j hj]; exact h3 j hj hadj
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun j hj => ?_, fun j hj hadj => ?_⟩
    · rw [h j hj]; exact h2 j hj
    · rw [h j hj]; exact h3 j hj hadj

private theorem term_lt (n : ℕ) (h : n < 4) : term n = seed n := by
  rw [term_eq, nextVal, if_pos h]

private theorem term_big {n : ℕ} (hn : 4 ≤ n) : term n = sInf {v : ℕ | Eligible term n v} := by
  rw [term_eq, nextVal, if_neg (by omega)]
  congr 1
  ext v
  exact eligible_congr (fun j hj => pre_stable hj) v

/-- A prime above every earlier entry is eligible. -/
private theorem nonempty_of {a : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, 0 < a j) :
    {v : ℕ | Eligible a n v}.Nonempty := by
  let M := (Finset.range n).sup a
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (M + 1)
  refine ⟨p, ?_⟩
  show Eligible a n p
  refine ⟨hprime.one_lt, fun j hj => ?_, fun j hj _ => ?_⟩
  · have : a j ≤ M := Finset.le_sup (Finset.mem_range.mpr hj)
    omega
  · have : a j ≤ M := Finset.le_sup (Finset.mem_range.mpr hj)
    exact hprime.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (h j hj) hd; omega)

private theorem term_pos (n : ℕ) : 1 < term n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · rw [term_lt n hn]
      interval_cases n <;> decide
    · rw [term_big (by omega)]
      have hS := nonempty_of (a := term) (n := n) (fun j hj => by have := ih j hj; omega)
      exact (show Eligible term n (sInf {v : ℕ | Eligible term n v}) from Nat.sInf_mem hS).1

private theorem greedy_term : Greedy term := by
  refine ⟨term_lt 0 (by norm_num), term_lt 1 (by norm_num), term_lt 2 (by norm_num),
    term_lt 3 (by norm_num), fun n hn => ?_⟩
  have hS := nonempty_of (a := term) (n := n) (fun j _ => by have := term_pos j; omega)
  rw [term_big hn]
  exact ⟨Nat.sInf_mem hS, fun v hv => Nat.sInf_le hv⟩

/-! ### Every greedy sequence: prime powers occur -/

private theorem legal {a : ℕ → ℕ} (hg : Greedy a) {j n : ℕ} (hj : j < n) :
    a j ≠ a n ∧ (Adjacent (position j) (position n) → Nat.Coprime (a n) (a j)) := by
  obtain ⟨h0, h1, h2, h3, hl⟩ := hg
  by_cases hn : 4 ≤ n
  · have he : Eligible a n (a n) := (hl n hn).1
    exact ⟨he.2.1 j hj, he.2.2 j hj⟩
  · have : n < 4 := by omega
    interval_cases n <;> interval_cases j <;>
      exact ⟨by simp only [h0, h1, h2, h3]; try decide,
        fun _ => by simp only [h0, h1, h2, h3]; try decide⟩

private theorem greedy_small {a : ℕ → ℕ} (hg : Greedy a) {n v : ℕ} (hn : 4 ≤ n)
    (hv : Eligible a n v) : a n ≤ v :=
  (hg.2.2.2.2 n hn).2 hv

private theorem greedy_inj {a : ℕ → ℕ} (hg : Greedy a) : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (legal hg h).1
  · exact h
  · exact absurd hij.symm (legal hg h).1

private theorem big_after {a : ℕ → ℕ} (hg : Greedy a) (m : ℕ) : ∃ T ≥ 4, ∀ j ≥ T, m < a j := by
  have hf := (Set.finite_Iic m).preimage (f := a) (greedy_inj hg).injOn
  obtain ⟨b, hb⟩ := hf.bddAbove
  refine ⟨b + 4, by omega, fun j hj => ?_⟩
  by_contra! h
  have e : j ≤ b := hb (show j ∈ a ⁻¹' Set.Iic m from h)
  omega

private theorem appears_power {a : ℕ → ℕ} (hg : Greedy a) {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ∃ n, a n = p ^ k := by
  have hm : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  by_contra h
  simp only [not_exists] at h
  obtain ⟨T, hT, hbig⟩ := big_after hg (p ^ k)
  have outside (j : ℕ) (hj : T ≤ j) : ¬ p ∣ a j := by
    intro hd
    have helig : Eligible a j (p ^ k) := by
      refine ⟨hm, fun i _ => h i, fun i hi hadj => ?_⟩
      exact (Nat.Coprime.of_dvd_left hd ((legal hg hi).2 hadj)).pow_left _
    exact absurd (greedy_small hg (by omega) helig) (not_le_of_gt (hbig j hj))
  obtain ⟨n, hn, hfar⟩ := far_after T T
  have helig : Eligible a n (p ^ k) := by
    refine ⟨hm, fun i _ => h i, fun i hi hadj => ?_⟩
    by_cases hearly : i < T
    · exact absurd hadj (hfar i hearly)
    · exact (hp.coprime_iff_not_dvd.2 (outside i (by omega))).pow_left _
  exact absurd (greedy_small hg (by omega) helig) (not_le_of_gt (hbig n hn))

private theorem single_avoid {a : ℕ → ℕ} (hg : Greedy a) {p : ℕ} (hp : p.Prime) :
    Avoids a {p} := by
  intro B
  let M := (Finset.range B).sup a
  obtain ⟨n, hn⟩ := appears_power hg hp (show 0 < M + 1 by omega)
  have hM : M + 1 < p ^ (M + 1) := Nat.lt_pow_self hp.one_lt
  have hlate : B ≤ n := by
    by_contra! h
    have : a n ≤ M := Finset.le_sup (Finset.mem_range.mpr h)
    omega
  refine ⟨n, hlate, fun j hj hadj q hq => ?_⟩
  obtain rfl := Finset.mem_singleton.mp hq
  have hc := (legal hg hj).2 hadj
  rw [hn] at hc
  exact hp.coprime_iff_not_dvd.1 ((Nat.coprime_pow_left_iff (Nat.succ_pos _) _ _).1 hc)

/-- Both steps follow from the conjecture: if every integer `> 1` occurs, every finite set of primes is
avoided by the earlier neighbours of arbitrarily late cells. -/
private theorem avoids_of_onto {a : ℕ → ℕ} (hg : Greedy a) (h : ∀ v, 1 < v → ∃ n, a n = v)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) : Avoids a P := by
  intro B
  let M := (Finset.range B).sup a
  let v := (M + 2) * ∏ p ∈ P, p
  have hP' : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp => (hP p hp).pos
  have hv : M < v := by dsimp [v]; nlinarith
  have hv' : 1 < v := by dsimp [v]; nlinarith
  obtain ⟨n, hn⟩ := h v hv'
  have hn' : B ≤ n := by
    by_contra! hl
    have : a n ≤ M := Finset.le_sup (Finset.mem_range.mpr hl)
    omega
  refine ⟨n, hn', fun j hj ha p hp hd => ?_⟩
  have hc := (legal hg hj).2 ha
  have hdv : p ∣ a n := by
    rw [hn]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hp) _
  exact ((hP p hp).coprime_iff_not_dvd.1 (Nat.Coprime.of_dvd_left hdv hc)) hd

/-- For every sequence obeying the greedy rule of the statement, two distinct primes are avoided together by
the earlier-filled neighbours of arbitrarily late cells. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      ∀ B : ℕ, ∃ n ≥ B, ∀ j < n, Adjacent (position j) (position n) → ¬ p ∣ a j ∧ ¬ q ∣ a j

/-- For every sequence obeying the greedy rule of the statement, avoidance of a set of at least two primes by
the earlier-filled neighbours of arbitrarily late cells extends to one further prime. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ P : Finset ℕ, 2 ≤ P.card → (∀ p ∈ P, p.Prime) →
      (∀ B : ℕ, ∃ n ≥ B, ∀ j < n, Adjacent (position j) (position n) → ∀ p ∈ P, ¬ p ∣ a j) →
      ∀ q : ℕ, q.Prime → q ∉ P →
        ∀ B : ℕ, ∃ n ≥ B, ∀ j < n, Adjacent (position j) (position n) →
          ∀ p ∈ insert q P, ¬ p ∣ a j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257332.main := by
  intro hpair hext
  have hg : Greedy term := greedy_term
  refine ⟨term, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2, fun m hm => ?_⟩
  have joint (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) : Avoids term P := by
    classical
    induction P using Finset.induction_on with
    | empty => exact fun B => ⟨B, le_rfl, by simp⟩
    | @insert x P hx ih =>
      have hp := hP x (Finset.mem_insert_self _ _)
      have hP' : ∀ p ∈ P, p.Prime := fun p h => hP p (Finset.mem_insert_of_mem h)
      by_cases h0 : P = ∅
      · subst h0
        simpa using single_avoid hg hp
      by_cases h1 : P.card = 1
      · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h1
        intro B
        obtain ⟨n, hn, hw⟩ := hpair term hg x b hp (hP' b (by simp)) (by simpa using hx) B
        refine ⟨n, hn, fun j hj hadj r hr => ?_⟩
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact (hw j hj hadj).1
        · obtain rfl := Finset.mem_singleton.mp hr
          exact (hw j hj hadj).2
      · exact hext term hg P
          (by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0); omega)
          hP' (ih hP') x hp hx
  by_cases hpow : IsPrimePow m
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).1 hpow
    exact appears_power hg hp hk
  · obtain ⟨B, hB, hlarge⟩ := big_after hg m
    obtain ⟨n, hn, hwindow⟩ :=
      joint m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) B
    by_contra habsent
    simp only [not_exists] at habsent
    have hv : Eligible term n m := by
      refine ⟨hm, fun j _ => habsent j, fun j hj hadj => ?_⟩
      apply Nat.coprime_of_dvd
      intro p hp hpm
      exact hwindow j hj hadj p (hp.mem_primeFactors hpm (by omega))
    exact absurd (greedy_small hg (by omega) hv) (not_le_of_gt (hlarge n hn))

end OMA.R_oeis_a257332_R1
