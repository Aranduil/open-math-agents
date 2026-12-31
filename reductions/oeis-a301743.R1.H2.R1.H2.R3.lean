import OMAReductions.R_oeis_a301743_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# A301743. Power-scale growth and one arithmetic progression without full growth of stuck prefixes

Credit: @Magicalliuning (Liuning Peng), with Antigravity (Gemini) and OpenAI Codex.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The greedy cut argument is adapted from @bjquinn (PR 385781), following
@brennanmceachran and @qxy2003; the full-growth propagation, minimal-stuck-prefix
compression, and arithmetic-progression lifting are adapted from `Absorb.lean`,
`Dilution.lean`, `Propagate.lean`, `Narrow.lean`, `ThickFlow.lean`,
`RichFailure.lean`, and `ArithmeticTrees.lean` in
https://github.com/Magicalliuning/math-research-supplements/tree/170f59d/increments/sum301.

Reduces `oeis-a301743.R1.H2.R1.H2` to two weak growth conditions:
* `H1`: Power-scale full growth of the attained values `Set.range a`.
* `H2`: Existence of a single arithmetic progression `r mod q` (`r < q`) in which
  minimal stuck decimal prefixes of `a` fail power-scale full growth.

Both hypotheses remain open (both are immediate consequences of the permutation
conjecture).
-/

namespace OMA.R_oeis_a301743_R1_H2_R1_H2_R3

open OMA.S_oeis_a301743
open scoped Classical

private theorem bernoulli_nat (a n : ℕ) : 1 + a * n ≤ (1 + a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    nlinarith [Nat.zero_le (a * n * a)]

private theorem double_step (u : ℕ) (hu : 0 < u) : 2 * u ^ u ≤ (u + 1) ^ u := by
  have aux (n : ℕ) : (u + n) * u ^ n ≤ u * (u + 1) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      have z := Nat.mul_le_mul_right (u + 1) ih
      nlinarith [Nat.zero_le (n * u ^ n)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < u by omega)
  nlinarith [aux u]

private theorem choose_block (b C : ℕ) (hb : 1 < b) :
    ∃ M : ℕ, 0 < M ∧ (1 + 2 * C * b * M) * (b - 1) ^ M ≤ b ^ M - 1 := by
  let u := b - 1
  have hu : 0 < u := by unfold u; omega
  let q := 8 * (C + 1) * b * b
  let M := u * (q + q)
  have hq : 0 < q := by unfold q; positivity
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M, hm, ?_⟩
  have sq : q * q < 2 ^ (q + q) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_pow_self (by decide)) (Nat.lt_pow_self (by decide))
  have hlow : 1 + 2 * C * b * M ≤ q * q := by
    have h1 : 1 + 2 * C * b * (u + u) ≤ q := by
      unfold q
      have sub : u ≤ b := by unfold u; omega
      nlinarith [Nat.mul_le_mul_left (C * b) sub, Nat.zero_le (C * b * b)]
    have h2 := Nat.mul_le_mul_right q h1
    unfold M
    nlinarith
  have base : (1 + 2 * C * b * M) * u ^ M < 2 ^ (q + q) * u ^ M :=
    Nat.mul_lt_mul_of_pos_right (hlow.trans_lt sq) (by positivity)
  have h2 : 2 ^ (q + q) * u ^ M ≤ b ^ M := by
    unfold M
    rw [pow_mul, pow_mul, ← mul_pow]
    apply Nat.pow_le_pow_left
    have eq : b = u + 1 := by unfold u; omega
    exact (double_step u hu).trans_eq (by rw [eq])
  exact Nat.le_sub_one_of_lt (base.trans_le h2)

private theorem round_up {b X : ℕ} (hb : 1 < b) (hx : 1 < X) :
    ∃ m, X ≤ b ^ m ∧ b ^ m < b * X := by
  have ex : ∃ m, X ≤ b ^ m := ⟨X, (Nat.lt_pow_self hb).le⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  have sp := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero => rw [he, pow_zero] at sp; omega
  | succ n =>
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left
      (lt_of_not_ge (Nat.find_min ex (show n < Nat.find ex by omega))) (by omega)

private theorem dilute {G : ℕ → Prop}
    (bad : ∃ b : ℕ, 1 < b ∧ ∀ t : ℕ, ((Finset.range (b ^ t)).filter G).card ≤ (b - 1) ^ t)
    (L : ℕ) (hL : 0 < L) :
    ∃ K : ℕ, ∀ D ≥ K, ∀ j : ℕ, 0 < j →
      L * ((Finset.range (D ^ j)).filter G).card ≤ (D - 1) ^ j := by
  obtain ⟨b, hb, hg⟩ := bad
  let u := b - 1
  have hu : 0 < u := by unfold u; omega
  let r := 2 * (b * L)
  have hr : 0 < r := by unfold r; positivity
  let K := b ^ (u * r)
  have hK : 1 < K := Nat.one_lt_pow (Nat.mul_pos hu hr).ne' hb
  refine ⟨K, ?_⟩
  intro D hD j hj
  have hd : 1 < D := hK.trans_le hD
  obtain ⟨m, hm, hm'⟩ := round_up hb (Nat.one_lt_pow hj.ne' hd)
  have he : u * (r * j) ≤ m := by
    apply (Nat.pow_le_pow_iff_right hb).mp
    rw [← Nat.mul_assoc, pow_mul]
    exact (Nat.pow_le_pow_left hD j).trans hm
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le he
  have boost : 2 ^ (r * j) * u ^ m ≤ b ^ m := by
    rw [hz, pow_add u, pow_add b, ← Nat.mul_assoc, pow_mul u, pow_mul b, ← mul_pow]
    have hu1 : u + 1 = b := by unfold u; omega
    have one := double_step u hu
    rw [hu1] at one
    exact Nat.mul_le_mul (Nat.pow_le_pow_left one _) (Nat.pow_le_pow_left (by unfold u; omega) _)
  have factor : 2 ^ j * (b * L) ≤ 2 ^ (r * j) := by
    have a : b * L ≤ (b * L) ^ j := Nat.le_self_pow hj.ne' _
    refine (Nat.mul_le_mul_left _ a).trans ?_
    rw [← mul_pow, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 2) (n := r)).le j
  have bound : ((Finset.range (D ^ j)).filter G).card ≤ u ^ m := by
    refine (Finset.card_le_card ?_).trans (hg m)
    intro x hx
    obtain ⟨h, hg'⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp h).trans_le hm), hg'⟩
  have scale : D ^ j ≤ 2 ^ j * (D - 1) ^ j := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) j
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b * 2 ^ j by positivity)
  calc
    _ = (2 ^ j * (b * L)) * ((Finset.range (D ^ j)).filter G).card := by ring
    _ ≤ 2 ^ (r * j) * u ^ m := Nat.mul_le_mul factor bound
    _ ≤ b ^ m := boost
    _ ≤ b * D ^ j := hm'.le
    _ ≤ b * (2 ^ j * (D - 1) ^ j) := Nat.mul_le_mul_left _ scale
    _ = _ := by rw [Nat.mul_assoc]

private theorem beats_linear {P : ℕ → Prop}
    (full : ∀ b : ℕ, 1 < b → ∃ k : ℕ, ∀ S : Finset ℕ,
      (∀ x, x < b ^ k → P x → x ∈ S) → (b - 1) ^ k < S.card)
    (b C : ℕ) (hb : 1 < b) :
    ∃ j : ℕ, 0 < j ∧ (1 + C * j) * (b - 1) ^ j < ((Finset.range (b ^ j)).filter P).card := by
  obtain ⟨M, hM, hs⟩ := choose_block b C hb
  obtain ⟨j, hj⟩ := full (b ^ M) (Nat.one_lt_pow hM.ne' hb)
  have hp : 0 < j := by
    by_contra! h
    have hz : j = 0 := by omega
    subst j
    have h0 := hj {0} (by intro x hx _; simp at hx; simp [show x = 0 by omega])
    simp at h0
  have high := hj ((Finset.range ((b ^ M) ^ j)).filter P)
    (fun x hx h => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, h⟩)
  rw [← pow_mul] at high
  refine ⟨M * j, Nat.mul_pos hM hp, lt_of_le_of_lt ?_ high⟩
  have ub := Nat.pow_le_pow_left hs j
  rw [mul_pow, ← pow_mul] at ub
  have co : 1 + C * (M * j) ≤ (1 + 2 * C * b * M) ^ j := by
    refine le_trans ?_ (bernoulli_nat _ _)
    have hcb : C ≤ 2 * C * b := by
      have h1 : C ≤ C * b := Nat.le_mul_of_pos_right _ (by omega)
      rw [Nat.mul_assoc]; omega
    rw [← Nat.mul_assoc C M]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcb)) _
  exact (Nat.mul_le_mul_right _ co).trans ub

private theorem price (u v : ℕ → ℕ) (b C : ℕ)
    (init : u 0 ≤ 1)
    (step : ∀ j, u (j + 1) ≤ (b - 1) * u j + C * v (j + 1))
    (cheap : ∀ j, 0 < j → v j ≤ (b - 1) ^ j) (j : ℕ) :
    u j ≤ (1 + C * j) * (b - 1) ^ j := by
  induction j with
  | zero => simpa
  | succ j ih =>
    refine (step j).trans ((Nat.add_le_add (Nat.mul_le_mul_left _ ih)
      (Nat.mul_le_mul_left _ (cheap _ (by omega)))).trans ?_)
    rw [pow_succ]
    exact le_of_eq (by ring)

private theorem propagate {P G : ℕ → Prop}
    (hg : ∀ b : ℕ, 1 < b → ∃ k : ℕ, ∀ S : Finset ℕ,
      (∀ x, x < b ^ k → P x → x ∈ S) → (b - 1) ^ k < S.card)
    (recurrence : ∀ K, ∃ b ≥ K, 1 < b ∧ ∃ C : ℕ, ∀ j : ℕ,
      ((Finset.range (b ^ (j + 1))).filter P).card ≤
        (b - 1) * ((Finset.range (b ^ j)).filter P).card +
          C * ((Finset.range (b ^ (j + 1))).filter G).card) :
    ∀ b : ℕ, 1 < b → ∃ k : ℕ, ∀ S : Finset ℕ,
      (∀ x, x < b ^ k → G x → x ∈ S) → (b - 1) ^ k < S.card := by
  by_contra bad
  push Not at bad
  have bad' : ∃ b : ℕ, 1 < b ∧ ∀ t : ℕ, ((Finset.range (b ^ t)).filter G).card ≤ (b - 1) ^ t := by
    obtain ⟨b, hb, h⟩ := bad
    refine ⟨b, hb, fun t => ?_⟩
    obtain ⟨S, hS, hs⟩ := h t
    exact (Finset.card_le_card (fun x hx => by
      obtain ⟨hx, hg'⟩ := Finset.mem_filter.mp hx
      exact hS _ (Finset.mem_range.mp hx) hg')).trans hs
  obtain ⟨K, hK⟩ := dilute bad' 1 (by decide)
  obtain ⟨b, hb, hb', C, step⟩ := recurrence K
  obtain ⟨j, _, hi⟩ := beats_linear hg b C hb'
  refine hi.not_ge (price (fun t => ((Finset.range (b ^ t)).filter P).card)
    (fun t => ((Finset.range (b ^ t)).filter G).card) b C ?_ step ?_ j)
  · rw [pow_zero]
    exact (Finset.card_filter_le (Finset.range 1) P).trans (by rw [Finset.card_range])
  · intro i h
    simpa only [one_mul] using hK b hb i h

private theorem strip (P : ℕ → Prop) (closed : ∀ x, P x → P (x / 10))
    {x : ℕ} (h : P x) (k : ℕ) : P (x / 10 ^ k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have hs := closed _ ih
    rwa [Nat.div_div_eq_div_mul, ← pow_succ] at hs

private theorem capacity (P : ℕ → Prop) (closed : ∀ x, P x → P (x / 10)) (n t : ℕ) :
    ((Finset.range (10 ^ (n + t))).filter P).card ≤
      10 ^ t * ((Finset.range (10 ^ n)).filter P).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, pow_succ' 10 t, Nat.mul_assoc]
    have h1 : ((Finset.range (10 ^ (n + t + 1))).filter P).card ≤
        10 * ((Finset.range (10 ^ (n + t))).filter P).card := by
      let U := (Finset.range (10 ^ (n + t))).filter P ×ˢ Finset.range 10
      have sub : (Finset.range (10 ^ (n + t + 1))).filter P ⊆
          U.image (fun z => 10 * z.1 + z.2) := by
        intro x hx
        obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hx
        have hq : x / 10 < 10 ^ (n + t) := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by
          rw [← pow_succ]; exact Finset.mem_range.mp hr)
        refine Finset.mem_image.mpr ⟨(x / 10, x % 10), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, closed x hp⟩,
           Finset.mem_range.mpr (by omega)⟩, by omega⟩
      exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans
        (by unfold U; rw [Finset.card_product, Finset.card_range, Nat.mul_comm]))
    exact h1.trans (Nat.mul_le_mul_left 10 ih)

private theorem first_loss (P : ℕ → Prop) {n k x : ℕ} (hx : x < 10 ^ (n + k))
    (hp : P x) (hno : ¬ P (x % 10 ^ n)) :
    ∃ j < k, ∃ q < 10 ^ k, ∃ y < 10 ^ (n + k), P y ∧
      (∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d)) ∧ y + 10 ^ (n + j + 1) * q = x := by
  have hex : ∃ i, P (x % 10 ^ (n + i)) := ⟨k, by rwa [Nat.mod_eq_of_lt hx]⟩
  have hs := Nat.find_spec hex
  have hk : Nat.find hex ≤ k := Nat.find_min' hex (by rwa [Nat.mod_eq_of_lt hx])
  cases he : Nat.find hex with
  | zero => rw [he, Nat.add_zero] at hs; exact (hno hs).elim
  | succ j =>
    rw [he] at hs hk
    have hq : x / 10 ^ (n + j + 1) < 10 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rw [← pow_add]
      exact hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨j, by omega, _, hq, _, lt_of_le_of_lt (Nat.mod_le x _) hx, hs,
      ⟨n + j, Nat.mod_lt _ (by positivity), ?_⟩, Nat.mod_add_div _ _⟩
    rw [← Nat.add_assoc n j 1,
      Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 10 (show n + j ≤ n + j + 1 by omega))]
    exact Nat.find_min hex (show j < Nat.find hex by omega)

private theorem missing_block (P : ℕ → Prop) (n k p : ℕ) (hp : p < 10 ^ k)
    (avoid : ∀ x, P x → x / 10 ^ n ≠ p) :
    let A := fun t => (Finset.range (10 ^ t)).filter P
    let B := fun t => (A t).filter (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d))
    (A (n + k)).card ≤ (10 ^ k - 1) * (A n).card + k * 10 ^ k * (B (n + k)).card := by
  intro A B
  let R := (Finset.range (10 ^ k)).erase p
  let S := (R ×ˢ A n).image (fun z => z.2 + 10 ^ n * z.1)
  let T := ((Finset.range k ×ˢ Finset.range (10 ^ k)) ×ˢ B (n + k)).image
    (fun z => z.2 + 10 ^ (n + z.1.1 + 1) * z.1.2)
  have sub : A (n + k) ⊆ S ∪ T := by
    intro x hx
    obtain ⟨hx, hpx⟩ := Finset.mem_filter.mp hx
    have hlt := Finset.mem_range.mp hx
    by_cases hy : P (x % 10 ^ n)
    · apply Finset.mem_union_left
      have hq : x / 10 ^ n < 10 ^ k := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
        rw [← pow_add, Nat.add_comm k n]; exact hlt)
      exact Finset.mem_image.mpr ⟨(x / 10 ^ n, x % 10 ^ n), Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨avoid x hpx, Finset.mem_range.mpr hq⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), hy⟩⟩,
        Nat.mod_add_div x _⟩
    · apply Finset.mem_union_right
      obtain ⟨j, hj, q, hq, y, hy', hpy, hbad, he⟩ := first_loss P hlt hpx hy
      exact Finset.mem_image.mpr ⟨((j, q), y), Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hq⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy', hpy⟩, hbad⟩⟩, he⟩
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  apply Nat.add_le_add
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, show R.card = 10 ^ k - 1 by
      unfold R; rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp), Finset.card_range]]
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]

private theorem minimize_loss {P : ℕ → Prop} {x d : ℕ}
    (hpx : P x) (hi : x < 10 ^ (d + 1)) (hn : ¬ P (x % 10 ^ d)) :
    ∃ y, (P y ∧ 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
      ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z) ∧
      y ≤ x ∧ y % 10 ^ d = x % 10 ^ d := by
  have ex : ∃ v, P v ∧ v % 10 ^ d = x % 10 ^ d := ⟨x, hpx, rfl⟩
  let y := Nat.find ex
  have hey : P y ∧ y % 10 ^ d = x % 10 ^ d := Nat.find_spec ex
  have le : y ≤ x := Nat.find_min' ex ⟨hpx, rfl⟩
  have lo : 10 ^ d ≤ y := by
    by_contra! lt
    exact hn (((Nat.mod_eq_of_lt lt).symm.trans hey.2) ▸ hey.1)
  refine ⟨y, ⟨hey.1, lo, le.trans_lt hi, ?_⟩, le, hey.2⟩
  exact fun z hlt hz hP => Nat.find_min ex hlt ⟨hP, hz.trans hey.2⟩

private theorem count_stuck (P St : ℕ → Prop)
    (hSt : ∀ y, St y ↔ ∃ d, P y ∧ 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
      ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z) (X : ℕ) :
    ((Finset.range X).filter (fun x => P x ∧ ∃ d, x < 10 ^ (d + 1) ∧ ¬ P (x % 10 ^ d))).card ≤
      9 * ((Finset.range X).filter St).card := by
  let S := (Finset.range X).filter St
  let U := Finset.Ico 1 10 ×ˢ S
  let restore : ℕ × ℕ → ℕ :=
    fun z => z.2 % 10 ^ (Nat.log 10 z.2) + 10 ^ (Nat.log 10 z.2) * z.1
  have sub : (Finset.range X).filter (fun x => P x ∧ ∃ d, x < 10 ^ (d + 1) ∧ ¬ P (x % 10 ^ d)) ⊆
      U.image restore := by
    intro x hx
    obtain ⟨hs, hpx, d, hi, hno⟩ := Finset.mem_filter.mp hx
    obtain ⟨y, sy, le, he⟩ := minimize_loss hpx hi hno
    have pow : 0 < 10 ^ d := by positivity
    have log : Nat.log 10 y = d :=
      (Nat.log_eq_iff (.inr ⟨by decide, (pow.trans_le sy.2.1).ne'⟩)).mpr ⟨sy.2.1, sy.2.2.1⟩
    have lo : 1 ≤ x / 10 ^ d :=
      (Nat.le_div_iff_mul_le pow).mpr (by rw [one_mul]; exact sy.2.1.trans le)
    have high : x / 10 ^ d < 10 :=
      (Nat.div_lt_iff_lt_mul pow).mpr (by rw [← pow_succ']; exact hi)
    refine Finset.mem_image.mpr ⟨(x / 10 ^ d, y), Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨lo, high⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (le.trans_lt (Finset.mem_range.mp hs)), (hSt y).mpr ⟨d, sy⟩⟩⟩, ?_⟩
    change y % 10 ^ (Nat.log 10 y) + 10 ^ (Nat.log 10 y) * (x / 10 ^ d) = x
    rw [log, he, Nat.mod_add_div]
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  unfold U
  rw [Finset.card_product, Nat.card_Ico]

private theorem charge_incomplete (P St Ri : ℕ → Prop)
    (closed : ∀ x, P x → P (x / 10)) (n t : ℕ)
    (hStP : ∀ y, St y → P y)
    (hRi : ∀ y, Ri y ↔ St y ∧ ∀ z < 10 ^ t, P (10 ^ t * y + z)) :
    ((Finset.range (10 ^ (n + t))).filter P).card +
        ((Finset.range (10 ^ n)).filter St).card ≤
      10 ^ t * ((Finset.range (10 ^ n)).filter P).card +
        ((Finset.range (10 ^ n)).filter Ri).card := by
  let W := 10 ^ t
  have hw : 0 < W := by unfold W; positivity
  let U := (Finset.range (10 ^ n)).filter P ×ˢ Finset.range W
  let V := U.filter fun z => P (W * z.1 + z.2)
  have miss : (Finset.range (10 ^ n)).filter St ⊆
      (U \ V).image Prod.fst ∪ (Finset.range (10 ^ n)).filter Ri := by
    intro x hx
    obtain ⟨lt, st⟩ := Finset.mem_filter.mp hx
    by_cases all : ∀ d < W, P (W * x + d)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨lt, (hRi x).mpr ⟨st, all⟩⟩)
    push Not at all
    obtain ⟨d, hd, bad⟩ := all
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, d), Finset.mem_sdiff.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨lt, hStP x st⟩, Finset.mem_range.mpr hd⟩,
       fun h => bad (Finset.mem_filter.mp h).2⟩, rfl⟩)
  have found : (Finset.range (10 ^ (n + t))).filter P ⊆ V.image (fun z => W * z.1 + z.2) := by
    intro x hx
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hx
    have e : W * (x / W) + x % W = x := by rw [Nat.add_comm, Nat.mod_add_div]
    have hq : x / W < 10 ^ n := (Nat.div_lt_iff_lt_mul hw).mpr (by
      unfold W; rw [← pow_add]; exact Finset.mem_range.mp hr)
    refine Finset.mem_image.mpr ⟨(x / W, x % W), Finset.mem_filter.mpr ⟨?_, ?_⟩, e⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hq, strip P closed hp t⟩, Finset.mem_range.mpr (Nat.mod_lt x hw)⟩
    · change P (W * (x / W) + x % W)
      rwa [e]
  have h1 := (Finset.card_le_card miss).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le le_rfl))
  have h2 := (Finset.card_le_card found).trans Finset.card_image_le
  have h3 := Finset.card_sdiff_add_card_eq_card (show V ⊆ U from Finset.filter_subset _ _)
  have eq : U.card = 10 ^ t * ((Finset.range (10 ^ n)).filter P).card := by
    unfold U W; rw [Finset.card_product, Finset.card_range, Nat.mul_comm]
  omega

private theorem combine_bounds (X Y Z A R W F G L : ℕ)
    (hw : 0 < W) (hf : 0 < F) (hg : 0 < G) (large : L ≤ G)
    (cap : Y ≤ W * X) (missing : Y ≤ (W - 1) * X + L * A) (children : Z + A ≤ F * Y + R) :
    G * Z ≤ (W * F * G - 1) * X + G * R := by
  have small := Nat.mul_le_mul_right A large
  have bound := Nat.mul_le_mul_left (G * F - 1) cap
  have c := Nat.mul_le_mul_left G children
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc G F Y] at c
  have aux (b a : ℕ) (hb : 0 < b) : (b - 1) * a + a = b * a := by
    rw [← Nat.succ_mul, show (b - 1).succ = b by omega]
  have h1 := aux W X hw
  have h2 := aux (G * F) Y (by positivity)
  have h3 := aux (G * F) (W * X) (by positivity)
  have h4 := aux (W * F * G) X (by positivity)
  have h5 : G * F * (W * X) = W * F * G * X := by ring
  omega

private theorem rich_growth {P St Ri : ℕ → Prop} (closed : ∀ x, P x → P (x / 10))
    (full : ∀ b : ℕ, 1 < b → ∃ k : ℕ, ∀ S : Finset ℕ,
      (∀ x, x < b ^ k → P x → x ∈ S) → (b - 1) ^ k < S.card)
    (p : ℕ) (absent : ∀ x, P x → ∀ n : ℕ, x / 10 ^ n ≠ p) (t : ℕ)
    (hSt : ∀ y, St y ↔ ∃ d, P y ∧ 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
      ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    (hRi : ∀ y, Ri y ↔ St y ∧ ∀ z < 10 ^ t, P (10 ^ t * y + z)) :
    ∀ b : ℕ, 1 < b → ∃ k : ℕ, ∀ S : Finset ℕ,
      (∀ x, x < b ^ k → Ri x → x ∈ S) → (b - 1) ^ k < S.card := by
  let k := p + 1
  let W := 10 ^ k
  let L := k * W * 9
  have hp : p < W := lt_trans (Nat.lt_succ_self p) (Nat.lt_pow_self (by decide))
  have hStP : ∀ y, St y → P y := fun y hy => by obtain ⟨_, hp, _⟩ := (hSt y).mp hy; exact hp
  apply propagate full
  intro K
  let h := K + L + 2
  let b := 10 ^ (k + t + h)
  have big : L ≤ 10 ^ h := (show L ≤ h by unfold h; omega).trans (Nat.lt_pow_self (by decide)).le
  have hb : k + t + h < b := Nat.lt_pow_self (by decide)
  refine ⟨b, by unfold h at hb; omega, by unfold h at hb; omega, 10 ^ h, ?_⟩
  intro j
  let n := (k + t + h) * j
  have base : b ^ j = 10 ^ n := (pow_mul _ _ _).symm
  have next : b ^ (j + 1) = 10 ^ (n + k + t + h) := by
    rw [pow_succ, base, show b = 10 ^ (k + t + h) from rfl, ← pow_add]
    congr 1; omega
  have hit := missing_block P n k p hp (fun x hx => absent x hx n)
  let B := ((Finset.range (10 ^ (n + k))).filter P).filter
    (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d))
  have sub : B ⊆ (Finset.range (10 ^ (n + k))).filter
      (fun x => P x ∧ ∃ d, x < 10 ^ (d + 1) ∧ ¬ P (x % 10 ^ d)) := by
    intro x hx
    simp only [B, Finset.mem_filter] at hx
    exact Finset.mem_filter.mpr ⟨hx.1.1, hx.1.2, hx.2⟩
  have ym : ((Finset.range (10 ^ (n + k))).filter P).card ≤
      (W - 1) * ((Finset.range (10 ^ n)).filter P).card +
        L * ((Finset.range (10 ^ (n + k))).filter St).card := by
    unfold L
    rw [Nat.mul_assoc (k * W) 9]
    exact hit.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((Finset.card_le_card sub).trans (count_stuck P St hSt _))) _)
  have hci := charge_incomplete P St Ri closed (n + k) t hStP hRi
  have hcap := capacity P closed n k
  have raw := combine_bounds
    ((Finset.range (10 ^ n)).filter P).card
    ((Finset.range (10 ^ (n + k))).filter P).card
    ((Finset.range (10 ^ (n + k + t))).filter P).card
    ((Finset.range (10 ^ (n + k))).filter St).card
    ((Finset.range (10 ^ (n + k))).filter Ri).card
    W (10 ^ t) (10 ^ h) L
    (by unfold W; positivity) (by positivity) (by positivity) big
    hcap ym hci
  have wide : W * 10 ^ t * 10 ^ h = b := by unfold W b; rw [← pow_add, ← pow_add]
  rw [wide] at raw
  have enlarge : (Finset.range (10 ^ (n + k))).filter Ri ⊆
      (Finset.range (10 ^ (n + k + t + h))).filter Ri := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp h1).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))), h2⟩
  have hfin : ((Finset.range (b ^ (j + 1))).filter P).card ≤
      10 ^ h * ((Finset.range (10 ^ (n + k + t))).filter P).card := by
    rw [next]; exact capacity P closed (n + k + t) h
  have hraw' : 10 ^ h * ((Finset.range (10 ^ (n + k + t))).filter P).card ≤
      (b - 1) * ((Finset.range (b ^ j)).filter P).card +
        10 ^ h * ((Finset.range (b ^ (j + 1))).filter Ri).card := by
    rw [next, base]
    exact raw.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_card enlarge)) _)
  exact hfin.trans hraw'

private theorem propagate_stuck {P : ℕ → Prop} (closed : ∀ x, P x → P (x / 10))
    {u t z : ℕ}
    (stuck : ∃ d, P u ∧ 10 ^ d ≤ u ∧ u < 10 ^ (d + 1) ∧
      ∀ y < u, y % 10 ^ d = u % 10 ^ d → ¬ P y)
    (hz : z < 10 ^ t) (inP : P (10 ^ t * u + z)) :
    ∃ d, P (10 ^ t * u + z) ∧ 10 ^ d ≤ 10 ^ t * u + z ∧ 10 ^ t * u + z < 10 ^ (d + 1) ∧
      ∀ y < 10 ^ t * u + z, y % 10 ^ d = (10 ^ t * u + z) % 10 ^ d → ¬ P y := by
  obtain ⟨d, _, lo, hi, none⟩ := stuck
  have pow : 0 < 10 ^ t := by positivity
  have xmod : (10 ^ t * u + z) % 10 ^ t = z := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
  have xdiv : (10 ^ t * u + z) / 10 ^ t = u := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ pow, Nat.div_eq_of_lt hz, Nat.zero_add]
  refine ⟨d + t, inP, ?_, ?_, ?_⟩
  · rw [Nat.add_comm d t, pow_add]
    exact (Nat.mul_le_mul_left _ lo).trans (Nat.le_add_right _ _)
  · rw [show d + t + 1 = t + (d + 1) by omega, pow_add]
    have e := Nat.mul_le_mul_left (10 ^ t) (show u + 1 ≤ 10 ^ (d + 1) from hi)
    rw [Nat.mul_succ] at e; omega
  intro y hy he hp
  have hy' : y % 10 ^ t = z := by
    have dvd := Nat.pow_dvd_pow 10 (show t ≤ d + t by omega)
    rw [← Nat.mod_mod_of_dvd y dvd, he, Nat.mod_mod_of_dvd _ dvd, xmod]
  have small : y / 10 ^ t < u := by
    by_contra! h
    have hx := Nat.mul_le_mul_left (10 ^ t) h
    have q := Nat.mod_add_div y (10 ^ t)
    rw [hy'] at q
    omega
  have match' : (y / 10 ^ t) % 10 ^ d = u % 10 ^ d := by
    have hv := congrArg (fun x : ℕ => x / 10 ^ t) he
    change y % 10 ^ (d + t) / 10 ^ t = (10 ^ t * u + z) % 10 ^ (d + t) / 10 ^ t at hv
    rwa [pow_add, Nat.mod_mul_left_div_self, Nat.mod_mul_left_div_self, xdiv] at hv
  exact none _ small match' (strip P closed hp t)

private theorem extend_growth {F G : ℕ → Prop}
    (g : ∀ b : ℕ, 1 < b → ∃ k : ℕ, ∀ S : Finset ℕ,
      (∀ x, x < b ^ k → F x → x ∈ S) → (b - 1) ^ k < S.card)
    (k : ℕ) (rule : ∀ p, F p → ∃ z < 10 ^ k, G (10 ^ k * p + z)) :
    ∀ b : ℕ, 1 < b → ∃ m : ℕ, ∀ S : Finset ℕ,
      (∀ x, x < b ^ m → G x → x ∈ S) → (b - 1) ^ m < S.card := by
  by_contra bad
  push Not at bad
  have bad' : ∃ b : ℕ, 1 < b ∧ ∀ t : ℕ, ((Finset.range (b ^ t)).filter G).card ≤ (b - 1) ^ t := by
    obtain ⟨b, hb, h⟩ := bad
    refine ⟨b, hb, fun t => ?_⟩
    obtain ⟨S, hS, hs⟩ := h t
    exact (Finset.card_le_card (fun x hx => by
      obtain ⟨hx, hg'⟩ := Finset.mem_filter.mp hx
      exact hS _ (Finset.mem_range.mp hx) hg')).trans hs
  obtain ⟨K, hK⟩ := dilute bad' 1 (by decide)
  let b := K + 10 ^ k + 2
  have wk : 0 < (10 : ℕ) ^ k := by positivity
  have hb : 1 < b := by unfold b; omega
  obtain ⟨j, hj, large⟩ := beats_linear g b b hb
  let S := (Finset.range (b ^ (j + 1))).filter G
  have cap : S.card ≤ (b - 1) ^ (j + 1) := by
    simpa only [one_mul] using hK b (by unfold b; omega) (j + 1) (by omega)
  have sub : (Finset.range (b ^ j)).filter F ⊆ S.image (fun y => y / 10 ^ k) := by
    intro p hp
    obtain ⟨hh, hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨z, hz, hg⟩ := rule p hp
    have lt : 10 ^ k * p + z < b ^ (j + 1) := by
      have h1 := Nat.mul_le_mul (show 10 ^ k ≤ b by unfold b; omega)
        (show p + 1 ≤ b ^ j from Finset.mem_range.mp hh)
      rw [Nat.mul_succ] at h1
      rw [pow_succ']; omega
    refine Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, hg⟩, ?_⟩
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hz, Nat.zero_add]
  have le := (Finset.card_le_card sub).trans (Finset.card_image_le.trans cap)
  rw [pow_succ'] at le
  have h : b - 1 ≤ 1 + b * j := by have := Nat.le_mul_of_pos_right b hj; omega
  exact large.not_ge (le.trans (Nat.mul_le_mul_right _ h))

private theorem reach_mod (x q r : ℕ) (hr : r < q) : ∃ z < q, (x + z) % q = r := by
  have h := Nat.mod_lt x (by omega : 0 < q)
  rcases le_or_gt (x % q) r with hle | hgt
  · refine ⟨r - x % q, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : r - x % q < q),
      Nat.add_sub_of_le hle, Nat.mod_eq_of_lt hr]
  · refine ⟨q + r - x % q, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : q + r - x % q < q),
      Nat.add_sub_of_le (by omega : x % q ≤ q + r), Nat.add_mod_left, Nat.mod_eq_of_lt hr]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385781
-- Adapted from the proof of main through the local ancestors lemma.
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem guarded_cut {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a)
    {n m d : ℕ} {u : List ℕ} (h : 12 ≤ n) (hm : 0 < m) (hd : d ≠ 0)
    (he : (Nat.digits 10 (a n)).reverse = (Nat.digits 10 m).reverse ++ d :: u) :
    ∃ i < n, a i = m := by
  let digits (x : ℕ) := (Nat.digits 10 x).reverse
  let sums (a : ℕ → ℕ) (i : ℕ) := a i + a (i + 1)
  have step (a : ℕ → ℕ) (n : ℕ) : digitStr a (n + 1) = digitStr a n ++ digits (a n) := by
    simp [digitStr, digits, List.range_succ]
  have pref (a : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) : digitStr a n <+: digitStr a m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction k with
    | zero => exact ⟨[], by simp⟩
    | succ k ih => exact ih.trans ⟨_, (step a (n + k)).symm⟩
  have agree {a f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a i = f i) : digitStr a n = digitStr f n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [step, step f, ih (fun i hi => h i (by omega)), h n (by omega)]
  let fib (t r k : ℕ) :=
    (Nat.rec (motive := fun _ => ℕ × ℕ) (t, r) (fun _ z => (z.2, z.1 + z.2)) k).1
  have fib_pos {t r : ℕ} (ht : 0 < t) (hr : 0 < r) (k : ℕ) : 0 < fib t r k := by
    induction k using Nat.twoStepInduction with
    | zero => exact ht
    | one => exact hr
    | more k ih _ => change 0 < fib t r k + _; omega

  have extend (a : ℕ → ℕ) (n r : ℕ) (pos : ∀ i ≤ n, 0 < a i)
      (inj : ∀ i ≤ n, ∀ j ≤ n, a i = a j → i = j)
      (fresh : ∀ i ≤ n, a i < r)
      (sync : digitStr (sums a) n = digitStr a (n + 1) ++ digits r) :
      ∃ f : ℕ → ℕ, Valid f ∧ (∀ i ≤ n, f i = a i) ∧ f (n + 1) = r := by
    let u := fib (a n) r
    let f (i : ℕ) := if i < n then a i else u (i - n)
    have after (k : ℕ) : f (n + k) = u k := by simp [f]
    have before (i : ℕ) (hi : i ≤ n) : f i = a i := by
      rcases lt_or_eq_of_le hi with h | rfl
      · simp [f, h]
      · simp [f, u, fib]
    have h0 := pos n le_rfl
    have hr : 0 < r := lt_trans h0 (fresh n le_rfl)
    have up : StrictMono u := strictMono_nat_of_lt_succ (by
      intro k
      cases k with
      | zero => exact fresh n le_rfl
      | succ k => change u (k + 1) < u k + u (k + 1); have := fib_pos h0 hr k; dsimp [u] at *; omega)
    have beyond {i j : ℕ} (hi : i ≤ n) (hj : n < j) : f i < f j := by
      rw [before i hi, show j = n + (j - n) by omega, after]
      exact (fresh i hi).trans_le (up.monotone (show 1 ≤ j - n by omega))
    have fi : Function.Injective f := by
      intro i j e
      by_cases hi : i ≤ n <;> by_cases hj : j ≤ n
      · exact inj i hi j hj ((before i hi).symm.trans (e.trans (before j hj)))
      · exact False.elim ((beyond hi (by omega)).ne e)
      · exact False.elim ((beyond hj (by omega)).ne e.symm)
      · have ee : u (i - n) = u (j - n) := by simpa [f, show ¬i < n by omega, show ¬j < n by omega] using e
        have := up.injective ee
        omega
    have fp (i : ℕ) : 0 < f i := by
      by_cases h : i ≤ n
      · rw [before i h]; exact pos i h
      · simp only [f, if_neg (show ¬i < n by omega)]; exact fib_pos h0 hr _
    have align (k : ℕ) : digitStr (sums f) (n + k) = digitStr f (n + k + 2) := by
      induction k with
      | zero =>
        rw [Nat.add_zero, step f (n + 1), after]
        have left := agree (a := sums f) (f := sums a) (n := n) (fun i h => by
          simp [sums, before i (by omega), before (i + 1) (by omega)])
        rw [left, sync, agree (a := f) (f := a) (n := n + 1) (fun i h => before i (by omega))]
        rfl
      | succ k ih =>
        change digitStr (sums f) ((n + k) + 1) = digitStr f ((n + k + 2) + 1)
        rw [step (sums f) (n + k), step f (n + k + 2), ih]
        congr 2
        change f (n + k) + f (n + (k + 1)) = f (n + (k + 2))
        rw [after, after, after]
    refine ⟨f, ⟨fp, fi, ?_⟩, before, after 1⟩
    intro N M
    have h := pref (sums f) (show M ≤ n + (N + M) by omega)
    rw [align] at h
    exact List.prefix_or_prefix_of_prefix (pref f (show N ≤ n + (N + M) + 2 by omega)) h

  let compat (A B : List ℕ) : Prop := A <+: B ∨ B <+: A
  have digits_start {v : ℕ} (hv : 0 < v) : ∃ h t, digits v = h :: t ∧ h ≠ 0 := by
    have hne : (Nat.digits 10 v) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hv.ne'
    have h := Nat.getLast_digit_ne_zero 10 hv.ne'
    rw [List.getLast_eq_head_reverse hne] at h
    change (digits v).head _ ≠ 0 at h
    have nz : digits v ≠ [] := fun eq => hne (List.reverse_eq_nil_iff.mp eq)
    exact ⟨(digits v).head nz, (digits v).tail, (List.cons_head_tail nz).symm, h⟩
  have cancel {A B P : List ℕ} : compat (P ++ A) (P ++ B) ↔ compat A B := by
    simp [compat]
  have mismatch {d e : ℕ} {x y : List ℕ} (hc : compat (d :: x) (e :: y)) : d = e := by
    rcases hc with ⟨t, h⟩ | ⟨t, h⟩ <;> simp_all
  have valid_cuts (f : ℕ → ℕ) (hf : Valid f) (n m : ℕ) :
      compat (digitStr f n) (digitStr (sums f) m) ∧
      (∀ t, digitStr (sums f) m ≠ digitStr f n ++ 0 :: t) ∧
      (∀ t, digitStr f n ≠ digitStr (sums f) m ++ 0 :: t) := by
    refine ⟨hf.2.2 n m, ?_, ?_⟩
    · intro t ht
      obtain ⟨h, r, hr, hn⟩ := digits_start (hf.1 n)
      have hc : compat (digitStr f (n + 1)) (digitStr (sums f) m) := hf.2.2 _ _
      rw [step, ht, hr] at hc
      exact hn (mismatch (cancel.mp hc))
    · intro t ht
      have hpos : 0 < sums f m := by dsimp [sums]; have := hf.1 m; omega
      obtain ⟨h, r, hr, hn⟩ := digits_start hpos
      have hc : compat (digitStr f n) (digitStr (sums f) (m + 1)) := hf.2.2 _ _
      rw [step, ht, hr] at hc
      exact hn (mismatch (cancel.mp hc)).symm

  let put (a : ℕ → ℕ) (n m i : ℕ) := if i = n then m else a i

  have insert_at (a : ℕ → ℕ) (ha : Valid a) (n m r : ℕ)
      (hm : 0 < m) (miss : ∀ i < n, a i ≠ m)
      (large : ∀ i < n, a i < r) (hmr : m < r)
      (sync : digitStr (sums (put a n m)) n = digitStr (put a n m) (n + 1) ++ digits r) :
      ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = m := by
    let b := put a n m
    have pre (i : ℕ) (h : i < n) : b i = a i := by simp [b, put, h.ne]
    have atn : b n = m := by simp [b, put]
    have pos (i : ℕ) (h : i ≤ n) : 0 < b i := by
      rcases lt_or_eq_of_le h with h | rfl
      · rw [pre i h]; exact ha.1 i
      · rwa [atn]
    have fresh (i : ℕ) (h : i ≤ n) : b i < r := by
      rcases lt_or_eq_of_le h with h | rfl
      · rw [pre i h]; exact large i h
      · rwa [atn]
    have inj (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j ≤ n) (e : b i = b j) : i = j := by
      rcases lt_or_eq_of_le hi with hi | rfl <;> rcases lt_or_eq_of_le hj with hj | rfl
      · exact ha.2.1 ((pre i hi).symm.trans (e.trans (pre j hj)))
      · exact False.elim (miss i hi ((pre i hi).symm.trans (e.trans atn)))
      · exact False.elim (miss j hj ((pre j hj).symm.trans (e.symm.trans atn)))
      · rfl
    obtain ⟨f, hf, hpre, _⟩ := extend b n r pos inj fresh sync
    exact ⟨f, hf, fun i hi => (hpre i hi.le).trans (pre i hi), (hpre n le_rfl).trans atn⟩

  let safe (a : ℕ → ℕ) (n r : ℕ) : Prop :=
    digitStr (sums a) n = digitStr a (n + 1) ++ digits r ∧
    (∀ i ≤ n, a i < r) ∧
    ((∀ i ≤ n, (digits (a i)).length < (digits r).length) ∨
      (digits (a n)).length = (digits r).length)

  let cut (r x : ℕ) : Prop :=
    ∃ u, digits r = digits x ++ u ∧ ∀ v, u ≠ 0 :: v

  have len_mono {x y : ℕ} (h : x ≤ y) : (digits x).length ≤ (digits y).length := by
    simp only [digits, List.length_reverse]
    rw [Nat.digits_length_le_iff (by decide : 1 < 10)]
    exact lt_of_le_of_lt h ((Nat.digits_length_le_iff (by decide : 1 < 10) y).mp le_rfl)

  have lt_by_len {x y : ℕ} (h : (digits x).length < (digits y).length) : x < y :=
    lt_of_not_ge (fun h' => h.not_ge (len_mono h'))

  have normal {u : List ℕ} (h : ∀ x ∈ u, x < 10) (h0 : ∀ v, u ≠ 0 :: v) :
      ∃ r, digits r = u := by
    refine ⟨Nat.ofDigits 10 u.reverse, ?_⟩
    unfold digits
    rw [Nat.digits_ofDigits 10 (by decide) _ (by simpa using h) ?_, List.reverse_reverse]
    intro hn
    rw [List.getLast_eq_head_reverse hn]
    cases u with
    | nil => simp at hn
    | cons x l =>
      have hx : x ≠ 0 := by rintro rfl; exact h0 l rfl
      simpa using hx

  have dig_bound (v : ℕ) : ∀ d ∈ digits v, d < 10 := by
    intro d hd
    exact Nat.digits_lt_base (by decide : 1 < 10) (by simpa [digits] using hd : d ∈ Nat.digits 10 v)

  have transition {a : ℕ → ℕ} {n r x : ℕ} (hs : safe a n r) (hp : 0 < a n)
      (hx : 0 < x) (hc : cut r x) :
      ∃ s, (∀ i ≤ n, a i < s) ∧ x < s ∧
      (((∀ i ≤ n, (digits (a i)).length < (digits s).length) ∧
         (digits x).length < (digits s).length) ∨ (digits x).length = (digits s).length) ∧
      digitStr (sums a) n ++ digits (a n + x) =
        digitStr a (n + 1) ++ digits x ++ digits s := by
    obtain ⟨hs, hi, hl⟩ := hs
    obtain ⟨u, hu, hn⟩ := hc
    have hy := len_mono (Nat.le_add_left x (a n))
    have hz := len_mono (Nat.le_add_right (a n) x)
    cases u with
    | nil =>
      have hr : r = x := Nat.digits_inj_iff.mp (List.reverse_injective (by simpa [digits] using hu : (Nat.digits 10 r).reverse = (Nat.digits 10 x).reverse))
      subst x
      refine ⟨a n + r, fun i h => (hi i h).trans_le (Nat.le_add_left _ _), by omega, ?_, by rw [hs]⟩
      rcases hy.eq_or_lt with h | h
      · exact Or.inr h
      · exact Or.inl ⟨fun i h' => lt_of_le_of_lt (len_mono (hi i h').le) h, h⟩
    | cons d v =>
      obtain ⟨s, he⟩ := normal (u := (d :: v) ++ digits (a n + x)) (by
        intro b hb
        rcases List.mem_append.mp hb with h | h
        · apply dig_bound r b; rw [hu]; exact List.mem_append_right _ h
        · exact dig_bound _ b h) (by
          intro w hw
          have hd := (List.cons.inj hw).1
          exact hn v (by rw [hd]))
      have h1 := congrArg List.length hu
      have h2 := congrArg List.length he
      simp only [List.length_append, List.length_cons] at h1 h2
      have hshort (i : ℕ) (h : i ≤ n) : (digits (a i)).length < (digits s).length := by
        rcases hl with l | l
        · have := l i h; omega
        · have := len_mono (hi i h).le; omega
      have hxs : (digits x).length < (digits s).length := by omega
      refine ⟨s, fun i h => lt_by_len (hshort i h), lt_by_len hxs, Or.inl ⟨hshort, hxs⟩, ?_⟩
      rw [hs, hu, he]
      simp only [List.append_assoc]

  have insert_cut {a : ℕ → ℕ} {n r x : ℕ} (hv : Valid a) (hs : safe a n r)
      (hx : 0 < x) (miss : ∀ i ≤ n, a i ≠ x) (hc : cut r x) :
      ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n + 1, f i = a i) ∧ f (n + 1) = x := by
    obtain ⟨s, hlt, hx', _, he⟩ := transition hs (hv.1 n) hx hc
    apply insert_at a hv (n + 1) x s hx (fun i h => miss i (by omega)) (fun i h => hlt i (by omega)) hx'
    have hp (i : ℕ) (h : i ≤ n) : put a (n + 1) x i = a i := by
      simp [put, show i ≠ n + 1 by omega]
    have hq : put a (n + 1) x (n + 1) = x := by simp [put]
    have l : digitStr (sums (put a (n + 1) x)) n = digitStr (sums a) n :=
      agree (fun i h => by simp [sums, hp i (by omega), hp (i + 1) (by omega)])
    have m : digitStr (put a (n + 1) x) (n + 1) = digitStr a (n + 1) :=
      agree (fun i h => hp i (by omega))
    rw [step (sums _) n, step (put _ _ _) (n + 1), l, m, hq, show sums (put a (n + 1) x) n = a n + x by
      simp only [sums, hp n le_rfl, hq]]
    exact he

  have lex_bound {a : ℕ → ℕ} {n r x : ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (hs : safe a n r) (hx : 0 < x) (miss : ∀ i ≤ n, a i ≠ x) (hc : cut r x) :
      a (n + 1) ≤ x := by
    obtain ⟨f, hf, he, hx'⟩ := insert_cut hv hs hx miss hc
    rw [ha (n + 1)]
    exact Nat.sInf_le ⟨f, hf, he, hx'⟩

  have actual_cut {a : ℕ → ℕ} {n r : ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (hs : safe a n r) : cut r (a (n + 1)) := by
    have hle : a (n + 1) ≤ r := lex_bound ha hv hs ((hv.1 n).trans (hs.2.1 n le_rfl))
      (fun i h => (hs.2.1 i h).ne) ⟨[], by simp, by simp⟩
    have hlen := len_mono hle
    obtain ⟨hc, h0, _⟩ := valid_cuts a hv (n + 1 + 1) n
    rw [step a (n + 1), hs.1] at hc h0
    have hpre : digits (a (n + 1)) <+: digits r := by
      rcases cancel.mp hc with h | ⟨u, hu⟩
      · exact h
      · have ht := congrArg List.length hu
        rw [List.length_append] at ht
        have nil : u = [] := List.length_eq_zero_iff.mp (by omega)
        rw [nil, List.append_nil] at hu
        rw [hu]
    obtain ⟨u, hu⟩ := hpre
    refine ⟨u, hu.symm, fun v he => h0 v ?_⟩
    rw [← hu, he, List.append_assoc]

  have advance {a : ℕ → ℕ} {n r : ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (hs : safe a n r) : ∃ s, safe a (n + 1) s := by
    obtain ⟨s, hlt, hx, hl, he⟩ := transition hs (hv.1 n) (hv.1 _) (actual_cut ha hv hs)
    refine ⟨s, ?_, ?_, ?_⟩
    · rw [step (sums a) n, step a (n + 1)]
      exact he
    · intro i hi
      rcases lt_or_eq_of_le hi with h | rfl
      · exact hlt i (by omega)
      · exact hx
    · rcases hl with ⟨hl, hl'⟩ | h
      · left
        intro i hi
        rcases lt_or_eq_of_le hi with h | rfl
        · exact hl i (by omega)
        · exact hl'
      · exact Or.inr h

  let seed (i : ℕ) := [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][i]?.getD 0

  have seed_extend : ∃ f, Valid f ∧ ∀ i ≤ 11, f i = seed i := by
    have pos : ∀ i : Fin 12, 0 < seed i := by decide
    have inj : ∀ i j : Fin 12, seed i = seed j → i = j := by decide
    have gt : ∀ i : Fin 12, seed i < 9100 := by decide
    have sync : digitStr (sums seed) 11 = digitStr seed 12 ++ digits 9100 := by decide
    obtain ⟨f, hf, hpre, _⟩ := extend seed 11 9100 (fun i hi => pos ⟨i, by omega⟩)
      (fun i hi j hj e => congrArg Fin.val (inj ⟨i, by omega⟩ ⟨j, by omega⟩ e))
      (fun i hi => gt ⟨i, by omega⟩) sync
    exact ⟨f, hf, hpre⟩

  let fits (U V : List ℕ) : Bool :=
    (U.isPrefixOf V && (V.drop U.length).head? != some 0) ||
    (V.isPrefixOf U && (U.drop V.length).head? != some 0)

  have fits_ok (a : ℕ → ℕ) (hv : Valid a) (n m : ℕ) :
      fits (digitStr a n) (digitStr (sums a) m) = true := by
    obtain ⟨hc, h0, h1⟩ := valid_cuts a hv n m
    unfold fits
    rw [Bool.or_eq_true]
    rcases hc with ⟨t, ht⟩ | ⟨t, ht⟩
    · left
      rw [← ht]
      cases t with
      | nil => simp
      | cons d u =>
        have hd : d ≠ 0 := by rintro rfl; exact h0 u ht.symm
        simp [hd]
    · right
      rw [← ht]
      cases t with
      | nil => simp
      | cons d u =>
        have hd : d ≠ 0 := by rintro rfl; exact h1 u ht.symm
        simp [hd]

  let allowed (n x : ℕ) : Bool :=
    fits (digitStr (put seed n x) (n + 1)) (digitStr (sums (put seed n x)) n)

  have rejected : ∀ n : Fin 12, ∀ x : Fin (seed n), 0 < (x : ℕ) →
      allowed n x = true → ∃ i : Fin n, seed i = x := by decide +kernel

  have initial {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) :
      ∀ i ≤ 11, a i = seed i := by
    obtain ⟨f, hf, hpre⟩ := seed_extend
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have high : a n ≤ seed n := by
        rw [ha n]
        exact Nat.sInf_le ⟨f, hf, fun i h => (hpre i (by omega)).trans (ih i h (by omega)).symm, hpre n hn⟩
      by_contra hne
      have low := high.lt_of_ne hne
      have he (i : ℕ) (h : i ≤ n) : put seed n (a n) i = a i := by
        rcases lt_or_eq_of_le h with h' | rfl
        · simp [put, h'.ne, ih i h' (by omega)]
        · simp [put]
      have he' : allowed n (a n) = true := by
        unfold allowed
        have hp : digitStr (put seed n (a n)) (n + 1) = digitStr a (n + 1) := agree (fun i h => he i (by omega))
        have hq : digitStr (sums (put seed n (a n))) n = digitStr (sums a) n := agree
          (fun i h => by simp only [sums, he i (by omega), he (i + 1) (by omega)])
        rw [hp, hq]
        exact fits_ok a hv _ _
      obtain ⟨i, hi⟩ := rejected ⟨n, by omega⟩ ⟨a n, low⟩ (hv.1 n) he'
      have ilt : i.val < n := i.isLt
      have eq := hv.2.1 ((ih i.val ilt (by omega)).trans hi)
      omega

  have first_safe {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) : safe a 11 9100 := by
    have h := initial ha hv
    have sh : digitStr (sums a) 11 = digitStr (sums seed) 11 :=
      agree (fun i hi => by simp only [sums, h i (by omega), h (i + 1) (by omega)])
    have th : digitStr a 12 = digitStr seed 12 := agree (fun i hi => h i (by omega))
    have hh : ∀ i : Fin 12, (digits (seed i)).length < (digits 9100).length := by decide
    have ht (i : ℕ) (hi : i ≤ 11) : (digits (a i)).length < (digits 9100).length := by
      rw [h i hi]; exact hh ⟨i, by omega⟩
    refine ⟨?_, fun i hi => lt_by_len (ht i hi), Or.inl ht⟩
    rw [sh, th]
    decide

  have safe_forever {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) (n : ℕ)
      (hn : 11 ≤ n) : ∃ r, safe a n r := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨9100, first_safe ha hv⟩
    | succ n hn ih =>
      obtain ⟨r, hr⟩ := ih
      exact advance ha hv hr

  have queue_rule {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (n : ℕ) (h : 11 ≤ n) :
      ∃ r, safe a n r ∧ cut r (a (n + 1)) ∧
      ∀ x, 0 < x → cut r x → (∀ i ≤ n, a i ≠ x) →
        a (n + 1) ≤ x ∧ ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n + 1, f i = a i) ∧ f (n + 1) = x := by
    obtain ⟨r, hr⟩ := safe_forever ha hv n h
    exact ⟨r, hr, actual_cut ha hv hr, fun x hx hc hm =>
      ⟨lex_bound ha hv hr hx hm hc, insert_cut hv hr hx hm hc⟩⟩

  change digits (a n) = digits m ++ d :: u at he
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨r, hs, ⟨w, hw, _⟩, hl⟩ := queue_rule ha hv n (by omega)
    have hc : cut r m := by
      refine ⟨d :: (u ++ w), ?_, by simp [hd]⟩
      rw [hw, he, List.append_assoc, List.cons_append]
    by_contra hno
    have hb := (hl m hm hc (fun i hi h' => hno ⟨i, by omega, h'⟩)).1
    have ht := len_mono hb
    rw [he, List.length_append, List.length_cons] at ht
    omega

private theorem quotient_prefix {p n x : ℕ} (hp : 0 < p) (he : x / 10 ^ n = p) :
    (Nat.digits 10 p).reverse <+: (Nat.digits 10 x).reverse := by
  have hlen : (Nat.digits 10 (x % 10 ^ n)).length ≤ n :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (Nat.mod_lt _ (by positivity))
  have hh := Nat.digits_append_zeroes_append_digits (b := 10)
    (k := n - (Nat.digits 10 (x % 10 ^ n)).length) (n := x % 10 ^ n) (by decide) hp
  rw [Nat.add_sub_of_le hlen, ← he, Nat.mod_add_div, he] at hh
  rw [← hh, List.reverse_append]
  exact ⟨_, rfl⟩

/-- Power-scale full growth of the attained values of the lexicographically
earliest valid stream. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    ∀ b : ℕ, 1 < b → ∃ k : ℕ, ∀ S : Finset ℕ,
      (∀ i, a i < b ^ k → a i ∈ S) → (b - 1) ^ k < S.card

/-- There exists an arithmetic progression `r mod q` (`r < q`) in which minimal
stuck decimal prefixes of `a` fail power-scale full growth. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    let P := fun x : ℕ => ∃ i, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
    let St := fun x : ℕ => ∃ d, P x ∧ 10 ^ d ≤ x ∧ x < 10 ^ (d + 1) ∧
      ∀ y < x, y % 10 ^ d = x % 10 ^ d → ¬ P y
    ∃ q r : ℕ, r < q ∧ ∃ b : ℕ, 1 < b ∧ ∀ k : ℕ, ∃ S : Finset ℕ,
      (∀ x, x < b ^ k → x % q = r → St x → x ∈ S) ∧ S.card ≤ (b - 1) ^ k

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R1.H2 := by
  intro hgrowth hthin a ha hv m N hm _ miss
  let P := fun x : ℕ => ∃ i, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
  let St := fun x : ℕ => ∃ d, P x ∧ 10 ^ d ≤ x ∧ x < 10 ^ (d + 1) ∧
    ∀ y < x, y % 10 ^ d = x % 10 ^ d → ¬ P y
  have hclosed : ∀ x, P x → P (x / 10) := by
    intro x hx
    by_cases hx0 : x = 0
    · simpa [hx0] using hx
    obtain ⟨i, hi⟩ := hx
    have e : Nat.digits 10 x = x % 10 :: Nat.digits 10 (x / 10) := by
      have eq := Nat.digits_add 10 (by decide) (x % 10) (x / 10) (by omega) (by omega)
      rwa [Nat.mod_add_div] at eq
    refine ⟨i, List.IsPrefix.trans ?_ hi⟩
    rw [e, List.reverse_cons]
    exact ⟨_, rfl⟩
  have hPfull : ∀ b : ℕ, 1 < b → ∃ k : ℕ, ∀ S : Finset ℕ,
      (∀ x, x < b ^ k → P x → x ∈ S) → (b - 1) ^ k < S.card := by
    intro b hb
    obtain ⟨k, hk⟩ := hgrowth a ha hv b hb
    refine ⟨k, fun S hS => hk S (fun i hi => hS (a i) hi ⟨i, ⟨[], by simp⟩⟩)⟩
  by_cases hex : ∃ j, a j = m
  · obtain ⟨j, hj⟩ := hex
    exact ⟨j, le_of_not_gt (fun hlt => miss j hlt hj), a, hv, fun _ _ => rfl, hj⟩
  · exfalso
    obtain ⟨q, r, hr, b, hb, hbad⟩ := hthin a ha hv
    let H := (Finset.range 12).sup a
    let p := 10 ^ H * (1 + 10 * m)
    have hbig : H < p := (Nat.lt_pow_self (by decide : 1 < 10)).trans_le
      (Nat.le_mul_of_pos_right _ (by omega))
    have habsent : ∀ x, P x → ∀ n : ℕ, x / 10 ^ n ≠ p := by
      intro x ⟨i, hi⟩ n eq
      obtain ⟨v, hv'⟩ := (quotient_prefix (by positivity : 0 < p) eq).trans hi
      have hj : 12 ≤ i := by
        by_contra! lt
        have hle : a i ≤ H := Finset.le_sup (f := a) (Finset.mem_range.mpr lt)
        have val := congrArg (fun w : List ℕ => Nat.ofDigits 10 w.reverse) hv'
        simp only [List.reverse_append, List.reverse_reverse, Nat.ofDigits_append,
          Nat.ofDigits_digits, List.length_reverse] at val
        have ht : p ≤ 10 ^ v.length * p := Nat.le_mul_of_pos_left _ (by positivity)
        omega
      have hd := Nat.digits_append_zeroes_append_digits (b := 10) (n := 0) (k := H)
        (by decide) (show 0 < 1 + 10 * m by omega)
      simp only [Nat.digits_zero, List.length_nil, Nat.zero_add, List.nil_append] at hd
      rw [Nat.digits_add 10 (by decide) 1 m (by decide) (Or.inl (by decide))] at hd
      change _ = Nat.digits 10 p at hd
      rw [← hd, List.reverse_append, List.reverse_cons, List.append_assoc, List.append_assoc] at hv'
      obtain ⟨j, _, he⟩ := guarded_cut ha hv hj (by omega : 0 < m) (d := 1) (by decide) hv'.symm
      exact hex ⟨j, he⟩
    let Ri := fun y : ℕ => St y ∧ ∀ z < 10 ^ q, P (10 ^ q * y + z)
    have hrich := rich_growth (St := St) (Ri := Ri) hclosed hPfull p habsent q
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    have hprog : ∀ b' : ℕ, 1 < b' → ∃ k : ℕ, ∀ S : Finset ℕ,
        (∀ x, x < b' ^ k → (x % q = r ∧ St x) → x ∈ S) → (b' - 1) ^ k < S.card := by
      apply extend_growth hrich q
      intro u ⟨huSt, huAll⟩
      obtain ⟨z, hz, hmod⟩ := reach_mod (10 ^ q * u) q r hr
      have hzpow : z < 10 ^ q := hz.trans (Nat.lt_pow_self (by decide : 1 < 10))
      exact ⟨z, hzpow, hmod, propagate_stuck hclosed huSt hzpow (huAll z hzpow)⟩
    obtain ⟨k, hk⟩ := hprog b hb
    obtain ⟨S, hS, hScard⟩ := hbad k
    exact (hk S (fun x hx ⟨hxm, hxs⟩ => hS x hx hxm hxs)).not_ge hScard

end OMA.R_oeis_a301743_R1_H2_R1_H2_R3
