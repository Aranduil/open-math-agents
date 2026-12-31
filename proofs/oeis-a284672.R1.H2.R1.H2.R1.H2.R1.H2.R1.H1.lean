import OMAReductions.R_oeis_a284672_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# A284672. Decimal blocks of powers of seven

The last five positions may be discarded. On the odd exponents in the
requested band, all ten digits occur in the next 101 positions, and
100 positions fail. For even exponents the sharp width is 104.
The same certificates give infinite progressions.

The multiplier 7^500 has first nonconstant digit 3 at position 5.
Each possible block of r further digits then occurs exactly once
in 10^r trials, even if we fix more initial digits beforehand.
This is the decimal full-period phenomenon of Hull and Dobell,
Random Number Generators (1962), Theorem 1. We prove it directly.
It gives an explicit upper bound for the exceptional set in both
unbounded branches of the reduction.

We use the period in @kimihiro64's reduction #325998, strengthened
by keeping the carry digit. The ten-bit scan is adapted from @qwe75983.
Source: https://github.com/lefttosolve2/open-math-agents/blob/b8e8476e5af431c7e40c8b1d861061bddeeb5d41/proofs/oeis-a284672.R1.H2.R1.H2.R1.H2.R1.H1.lean
See also the unrestricted numerical observation by @perturbedmuffin in board note 538409.
-/

namespace SevenBlocks

open OMA.S_oeis_a284672

private lemma linear {m x : ℕ} (h : m ∣ x*x) (j : ℕ) :
    (1+x)^j ≡ 1 + j*x [MOD m] := by
  induction j with
  | zero => simp only [pow_zero, zero_mul, add_zero]; exact Nat.ModEq.refl _
  | succ j ih =>
    rw [pow_succ]
    refine (ih.mul_right (1+x)).trans ?_
    rw [show (1+j*x)*(1+x) = 1 + (j+1)*x + j*(x*x) by ring]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right h _)

private lemma liftTen (a d : ℕ) (ha : 0 < a) (hd : 100 ∣ d)
    (h : a ≡ 1 + 3*d [MOD 10*d]) :
    a^10 ≡ 1 + 3*(10*d) [MOD 10*(10*d)] := by
  obtain ⟨x, rfl⟩ : ∃ x : ℕ, a = 1+x := ⟨a-1, by omega⟩
  have e : x ≡ 3*d [MOD 10*d] := h.add_left_cancel' 1
  have dx : d ∣ x := Nat.modEq_zero_iff_dvd.mp
    ((e.of_dvd (dvd_mul_left d 10)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left d 3)))
  have sq : 10*(10*d) ∣ x*x := by
    rw [← mul_assoc]
    exact mul_dvd_mul (hd.trans dx) dx
  refine (linear sq 10).trans ?_
  rw [show 3*(10*d) = 10*(3*d) by ring]
  exact (e.mul_left' 10).add_left 1

theorem carry (r : ℕ) :
    7^(500*10^r) ≡ 1 + 3*10^(r+5) [MOD 10*10^(r+5)] := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    have hd : 100 ∣ (10 : ℕ)^(r+5) := by
      change (10 : ℕ)^2 ∣ 10^(r+5)
      exact pow_dvd_pow _ (by omega)
    rw [pow_succ (10 : ℕ) r, ← mul_assoc, pow_mul,
      show r.succ + 5 = r + 5 + 1 by omega, pow_succ' (10 : ℕ) (r+5)]
    exact liftTen (7^(500*10^r)) _ (by positivity) hd ih

theorem period (r t : ℕ) :
    7^(500*t) ≡ 1 [MOD 10^(r+5)] ↔ 10^r ∣ t := by
  induction r generalizing t with
  | zero =>
    simp only [pow_zero, one_dvd, iff_true, zero_add]
    rw [pow_mul]
    have h : 7^500 ≡ 1 [MOD 10^5] := by decide +kernel
    simpa only [one_pow] using h.pow t
  | succ r ih =>
    have filt : 7^(500*t) ≡ 1 [MOD 10^(r.succ+5)] → 10^r ∣ t :=
      fun h => (ih t).mp (h.of_dvd (pow_dvd_pow 10 (by omega)))
    by_cases ht : 10^r ∣ t
    · obtain ⟨j, rfl⟩ := ht
      have hd : (10 : ℕ) ∣ 10^(r+5) := dvd_pow_self _ (by omega)
      have sq : 10*10^(r+5) ∣ (3*10^(r+5))*(3*10^(r+5)) :=
        mul_dvd_mul (hd.trans (dvd_mul_left _ 3)) (dvd_mul_left _ 3)
      have h := ((carry r).pow j).trans (linear sq j)
      rw [← pow_mul, mul_assoc 500, ← mul_assoc j] at h
      rw [show r.succ+5 = r+5+1 by omega, pow_succ' (10 : ℕ) (r+5),
        pow_succ (10 : ℕ) r]
      have hp : 0 < (10 : ℕ)^r := by positivity
      have hd' : 0 < (10 : ℕ)^(r+5) := by positivity
      constructor
      · intro h₀
        have aux := Nat.add_modEq_left_iff.mp (h.symm.trans h₀)
        rw [mul_comm 10, mul_comm (j*3)] at aux
        have hj : 10 ∣ j := (show Nat.Coprime 10 3 by decide).dvd_of_dvd_mul_right
          (Nat.dvd_of_mul_dvd_mul_left hd' aux)
        exact mul_dvd_mul_left _ hj
      · intro h₀
        have hj := Nat.dvd_of_mul_dvd_mul_left hp h₀
        exact h.trans (Nat.add_modEq_left_iff.mpr
          (mul_dvd_mul (dvd_mul_of_dvd_left hj 3) (dvd_refl _)))
    · exact iff_of_false (fun h => ht (filt h)) (fun h =>
        ht (dvd_trans (pow_dvd_pow 10 (Nat.le_succ _)) h))


/-- The zero-based decimal column j, with leading zero padding. -/
def digit (k j : ℕ) : Fin 10 :=
  ⟨7^k / 10^j % 10, Nat.mod_lt _ (by decide)⟩

def word (k b r : ℕ) : Fin r → Fin 10 :=
  fun i => digit k (b+5+i.val)

private theorem same {k l m i : ℕ} (h : 7^k ≡ 7^l [MOD 10^m]) (hi : i < m) :
    digit k i = digit l i := by
  have he : 7^k % (10^i * 10) = 7^l % (10^i * 10) :=
    h.of_dvd (by rw [← pow_succ]; exact pow_dvd_pow _ hi)
  apply Fin.ext
  change 7^k / 10^i % 10 = 7^l / 10^i % 10
  rw [← Nat.mod_mul_right_div_self, he, Nat.mod_mul_right_div_self]

private theorem rebuild {k l b : ℕ} (h₀ : 7^k ≡ 7^l [MOD 10^(b+5)]) (r : ℕ)
    (h : word k b r = word l b r) : 7^k ≡ 7^l [MOD 10^(b+5+r)] := by
  induction r with
  | zero => exact h₀
  | succ r ih =>
    have h₁ := ih (funext (fun i => congrFun h i.castSucc))
    have h₂ := congrArg Fin.val (congrFun h (Fin.last r))
    change 7^k / 10^(b+5+r) % 10 = 7^l / 10^(b+5+r) % 10 at h₂
    have hm : 7^k % 10^(b+5+r) = 7^l % 10^(b+5+r) := h₁
    unfold Nat.ModEq
    rw [← Nat.add_assoc, pow_succ, Nat.mod_mul, Nat.mod_mul (x := 7^l), hm, h₂]

def step (b s : ℕ) : ℕ := 500 * (10^b * s)

private theorem move (a b r s j : ℕ) (hs : Nat.Coprime 10 s) :
    7^(a + step b s * j) ≡ 7^a [MOD 10^(b+5+r)] ↔ 10^r ∣ j := by
  have hcp : Nat.Coprime (10^(b+5+r)) (7^a) :=
    ((show Nat.Coprime 10 7 by decide).pow_left _).pow_right _
  rw [pow_add 7, step, Nat.mul_assoc 500, Nat.mul_assoc (10^b)]
  have e := period (b+r) (10^b*(s*j))
  rw [show b+r+5 = b+5+r by omega, pow_add 10 b r] at e
  constructor
  · intro h
    have h' : 7^(500*(10^b*(s*j))) ≡ 1 [MOD 10^(b+5+r)] := by
      apply Nat.ModEq.cancel_left_of_coprime hcp
      rwa [mul_one]
    exact (hs.pow_left r).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left (by positivity) (e.mp h'))
  · intro h
    have h' := e.mpr (mul_dvd_mul_left _ (dvd_mul_of_dvd_right h s))
    simpa only [mul_one] using h'.mul_left (7^a)

/-- Whatever low digits have already been fixed, the next block runs
through each decimal word exactly once on a complete progression. -/
theorem permutation (a b r s : ℕ) (hs : Nat.Coprime 10 s) :
    Function.Bijective (fun j : Fin (10^r) => word (a + step b s * j.val) b r) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp⟩
  have ordered : ∀ i j : Fin (10^r), i ≤ j →
      word (a + step b s * i.val) b r = word (a + step b s * j.val) b r → i = j := by
    intro i j hij eq
    have hj : j.val = i.val + (j.val-i.val) := by omega
    let u := a + step b s * i.val
    have hsub : a + step b s * j.val = u + step b s * (j.val-i.val) := by
      conv => lhs; rw [hj, mul_add, ← add_assoc]
    rw [hsub] at eq
    have h₀ : 7^(u + step b s * (j.val-i.val)) ≡ 7^u [MOD 10^(b+5)] :=
      (move u b 0 s _ hs).mpr (by simp)
    have hdiv := (move u b r s _ hs).mp (rebuild h₀ r eq.symm)
    have hz : j.val - i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
    exact Fin.ext (by omega)
  intro i j eq
  rcases le_total i j with h|h
  · exact ordered i j h eq
  · exact (ordered j i h eq.symm).symm

private theorem genuine (x i : ℕ) (h : 10^i ≤ x) :
    x / 10^i % 10 ∈ Nat.digits 10 x := by
  have hx : x ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < (10 : ℕ)^i) h).ne'
  induction i generalizing x with
  | zero =>
    rw [Nat.digits_eq_cons_digits_div (by decide) hx, pow_zero, Nat.div_one]
    exact List.mem_cons_self
  | succ i ih =>
    rw [pow_succ] at h
    have hh := (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr h
    rw [Nat.digits_eq_cons_digits_div (by decide) hx, pow_succ', ← Nat.div_div_eq_div_mul]
    exact List.mem_cons_of_mem _ (ih _ hh (by
      exact (lt_of_lt_of_le (by positivity : 0 < (10 : ℕ)^i) hh).ne'))

private theorem pan {k b r : ℕ} (large : 2*(b+5+r) ≤ k)
    (h : Function.Surjective (word k b r)) : Pan k := by
  intro d hd
  obtain ⟨i, hi⟩ := h ⟨d, hd⟩
  have hh : 7^k / 10^(b+5+i.val) % 10 = d := congrArg Fin.val hi
  rw [← hh]
  apply genuine
  calc
    10^(b+5+i.val) ≤ ((7 : ℕ)^2)^(b+5+i.val) :=
      Nat.pow_le_pow_left (by decide) _
    _ ≤ 7^k := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A uniform exception bound, also inside any progression obtained by
fixing additional low positions. The initial size condition prevents
counting a padded zero as a genuine digit. -/
theorem exceptions (a b r s : ℕ) (hs : Nat.Coprime 10 s)
    (large : 2*(b+5+r) ≤ a) (J : Finset (Fin (10^r)))
    (bad : ∀ j ∈ J, ¬ Pan (a + step b s * j.val)) :
    J.card ≤ 10 * 9^r := by
  classical
  let block := fun j : Fin (10^r) => word (a + step b s * j.val) b r
  let missing := fun d : Fin 10 => Finset.univ.filter fun j => ∀ i, block j i ≠ d
  have cover : J ⊆ Finset.univ.biUnion missing := by
    intro j hj
    have fail : ¬ Function.Surjective (block j) :=
      fun h => bad j hj (pan (b := b) (r := r) (by omega) h)
    unfold Function.Surjective at fail
    push Not at fail
    obtain ⟨d, hd⟩ := fail
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hd⟩⟩
  have one (d : Fin 10) : (missing d).card ≤ 9^r := by
    let f : ↥(missing d) → Fin r → {z : Fin 10 // z ≠ d} := fun j i =>
      ⟨block j.val i, (Finset.mem_filter.mp j.property).2 i⟩
    have hf : Function.Injective f := by
      intro j l h
      apply Subtype.ext
      apply (permutation a b r s hs).injective
      exact funext fun i => congrArg Subtype.val (congrFun h i)
    have hc : Fintype.card {z : Fin 10 // z ≠ d} = 9 := by fin_cases d <;> decide
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, hc] using
      Fintype.card_le_of_injective f hf
  calc
    J.card ≤ (Finset.univ.biUnion missing).card := Finset.card_le_card cover
    _ ≤ ∑ d, (missing d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d : Fin 10, 9^r := Finset.sum_le_sum fun d _ => one d
    _ = 10 * 9^r := by simp

/-- In any interval of length 500·10^r, the exceptional proportion is at
most 10·(9/10)^r plus a correction for the first 2·(5+r) exponents. -/
theorem interval (N r : ℕ) (J : Finset ℕ)
    (hJ : ∀ k ∈ J, N ≤ k ∧ k < N + 500 * 10^r ∧ ¬ Pan k) :
    J.card ≤ 2*(5+r) + 5000 * 9^r := by
  classical
  let base := max N (2*(5+r))
  let val := fun (i : ℕ) (j : Fin (10^r)) => base + i + 500 * j.val
  let miss := fun i => Finset.univ.filter fun j => ¬ Pan (val i j)
  let part := fun i => (miss i).image (val i)
  have small (i : ℕ) : (part i).card ≤ 10 * 9^r := by
    apply Finset.card_image_le.trans
    apply exceptions (base+i) 0 r 1 (by decide) (by unfold base; omega)
    exact fun j hj => (Finset.mem_filter.mp hj).2
  have sub (S : Finset ℕ) (mem : ∀ i < 500, i ∈ S) :
      J ⊆ Finset.range (2*(5+r)) ∪ S.biUnion part := by
    intro k hk
    have lo := (hJ k hk).1
    have hi := (hJ k hk).2.1
    have bad := (hJ k hk).2.2
    refine Finset.mem_union.mpr (or_iff_not_imp_left.mpr fun h => ?_)
    have hn : ¬ k < 2*(5+r) := fun e => h (Finset.mem_range.mpr e)
    have h₀ : base ≤ k := by unfold base; omega
    have h₁ : k < base + 500*10^r := by unfold base; omega
    let i := (k-base) % 500
    let j : Fin (10^r) := ⟨(k-base)/500, by omega⟩
    have eq : val i j = k := by dsimp [val, i, j]; omega
    refine Finset.mem_biUnion.mpr
      ⟨i, mem _ (Nat.mod_lt _ (by decide)), Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eq⟩⟩
    rwa [eq]
  have total : ((Finset.range 500).biUnion part).card ≤ 5000 * 9^r := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range 500, 10 * 9^r := Finset.sum_le_sum fun i _ => small i
      _ = 5000 * 9^r := by simp [← mul_assoc]
  have h := sub (Finset.range 500) (fun _ hi => Finset.mem_range.mpr hi)
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_range]
  exact Nat.add_le_add_left total _

-- Credit: @qwe75983 with OpenAI Codex for the bit mask in the previous interval.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b8e8476e5af431c7e40c8b1d861061bddeeb5d41/proofs/oeis-a284672.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Here the length bound makes every position genuine, even after x reaches zero.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, mask => mask == 1023
  | t+1, x, mask =>
    if mask = 1023 then true
    else scan t (x / 10) (mask ||| 2^(x % 10))

private def good (r k : ℕ) :=
  scan r (7^k % 10^(5+r) / 10^5) 0

private lemma sound {d : ℕ} (hd : d < 10) (r x mask : ℕ)
    (h : scan r x mask = true) :
    mask.testBit d = true ∨ ∃ i < r, x / 10^i % 10 = d := by
  have full : Nat.testBit 1023 d = true := by
    rw [show 1023 = 2^10 - 1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_true hd]
  induction r generalizing x mask with
  | zero =>
    simp only [scan, beq_iff_eq] at h
    exact .inl (h.symm ▸ full)
  | succ r ih =>
    rw [scan] at h
    split at h
    · next eq => exact .inl (eq.symm ▸ full)
    rcases ih _ _ h with hbit | ⟨i, hi, eq⟩
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_iff] at hbit
      rcases hbit with hbit | eq
      · exact .inl hbit
      · exact .inr ⟨0, by omega, by simpa only [pow_zero, Nat.div_one] using eq⟩
    · refine .inr ⟨i+1, by omega, ?_⟩
      rwa [pow_succ', ← Nat.div_div_eq_div_mul]

private lemma goodWord {r k : ℕ} (h : good r k = true) :
    Function.Surjective (word k 0 r) := by
  intro d
  obtain ⟨i, hi, eq⟩ := (sound d.isLt r (7^k % 10^(5+r) / 10^5) 0 h).resolve_left
    (by simp)
  refine ⟨⟨i, hi⟩, Fin.ext ?_⟩
  change 7^k / 10^(5+i) % 10 = d.val
  rw [Nat.div_div_eq_div_mul, ← pow_add] at eq
  have div : 10^(5+i) * 10 ∣ (10 : ℕ)^(5+r) := by
    rw [← pow_succ]
    exact pow_dvd_pow _ (by omega)
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ div,
    Nat.mod_mul_right_div_self] at eq
  exact eq

def width (k : ℕ) : ℕ := if k % 2 = 1 then 101 else 104

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem tests (j : Fin 220) :
    ∀ i : Fin 100, good (if i.val % 2 = 0 then 101 else 104)
      (22001 + (100 * j.val + i.val)) = true := by
  fin_cases j <;> decide +kernel

/-- Sharp windows for the two parities. Position zero is the units digit. -/
theorem window (k : ℕ) (lo : 22000 < k) (hi : k ≤ 44000) :
    Function.Surjective (word k 0 (width k)) := by
  let j : Fin 220 := ⟨(k-22001)/100, by omega⟩
  let i : Fin 100 := ⟨(k-22001)%100, by omega⟩
  have he : 22001 + (100*j.val + i.val) = k := by dsimp [i,j]; omega
  have hw : (if i.val % 2 = 0 then 101 else 104) = width k := by
    unfold width
    dsimp [i]
    split <;> split <;> omega
  have h := tests j i
  rw [he, hw] at h
  exact goodWord h

theorem sharp :
    (∀ i : Fin 100, word 23759 0 100 i ≠ 3) ∧
    (∀ i : Fin 103, word 40882 0 103 i ≠ 1) := by decide +kernel

/-- All higher lifts of every tested exponent retain the certified block. -/
theorem progressions (k : ℕ) (lo : 22000 < k) (hi : k ≤ 44000) (j : ℕ) :
    Pan (k + 500*10^(width k)*j) := by
  let r := width k
  have he : 7^(k + 500*10^r*j) ≡ 7^k [MOD 10^(0+5+r)] := by
    rw [Nat.mul_assoc 500]
    exact (move k 0 r 1 (10^r*j) (by decide)).mpr (dvd_mul_right _ _)
  apply pan (b := 0) (r := r)
  · have hr : r ≤ 104 := by unfold r width; split <;> decide
    change 2*(0+5+r) ≤ k + 500*10^r*j
    omega
  intro d
  obtain ⟨i, eq⟩ := window k lo hi d
  exact ⟨i, (same he (i := 0+5+i.val) (by have := i.isLt; unfold r; omega)).trans eq⟩

end SevenBlocks

theorem OMA.solution : OMA.R_oeis_a284672_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi _ _
  simpa only [Nat.mul_zero, Nat.add_zero] using SevenBlocks.progressions k lo hi 0
