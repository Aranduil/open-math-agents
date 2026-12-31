import OMAReductions.R_oeis_a303462_R1_H2_R2

-- Reduction oeis-a303462.R1.H2.R2.H2.R1 of step oeis-a303462.R1.H2.R2.H2
-- Credit: @Magicalliuning (Liuning Peng)
-- Source: https://oeis.org/A303462

/-!
Reduce pointwise one-leading-digit descent (`oeis-a303462.R1.H2.R2.H2`) to three
structural statements on the attained value set of A303462:

* `H1` (polynomial lower density): the attained values below `10^n` (with `0`)
  have cardinality `≫ 10^n / n^d` for some `d`. (Provable unconditionally via
  periodic-ray lifting or quantitative TV normality.)
* `H2` (guarded right truncation): removing a nonzero decimal suffix from any
  term `a (k+1)` produces an earlier term `a (i+1)`. (Provable unconditionally
  from the local greedy criterion.)
* `H3` (vanishing stuck proportion): among attained values below `10^n`, the
  fraction failing one-leading-digit descent tends to `0` as `n → ∞`.

`H1` yields arbitrarily large near-maximal growth windows `|A(n+k)| > (10^k - 1/2) |A(n)|`.
Combined with `H3` and finite-set counting (`leading_block`), every block `10*m + 1`
appears as a leading prefix of some attained value, whence `H2` places `m` in the
image of `a`, closing one-leading-digit descent.
-/

namespace OMA.R_oeis_a303462_R1_H2_R2_H2_R1

open OMA.S_oeis_a303462
open Filter
open scoped Classical

/-- Polynomial lower density of the attained values (with `0`) below `10^n`. -/
def H1 : Prop :=
  ∃ C d : ℕ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ S : Finset ℕ,
      (∀ x ∈ S, x < 10 ^ n ∧ (x = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ a i = x)) ∧
      10 ^ n ≤ C * n ^ d * S.card

/-- Guarded right truncation: removing a positive decimal suffix from a term
yields an earlier term. -/
def H2 : Prop :=
  ∀ x z k : ℕ, 0 < x → 0 < z →
    a (k + 1) = 10 ^ (Nat.digits 10 z).length * x + z →
    ∃ i < k, a (i + 1) = x

/-- Asymptotically vanishing proportion of attained values below `10^n` that fail
one-leading-digit descent. -/
def H3 : Prop :=
  ∀ C : ℕ, 0 < C → ∃ N : ℕ, ∀ n ≥ N,
    ∀ F A : Finset ℕ,
      (∀ x, x ∈ A ↔ x < 10 ^ n ∧ (x = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ a i = x)) →
      (∀ x, x ∈ F ↔ x ∈ A ∧ ∃ d : ℕ, 10 ^ d ≤ x ∧ x < 10 ^ (d + 1) ∧ 0 < x % 10 ^ d ∧
        ∀ y < x, y % 10 ^ d = x % 10 ^ d → ¬(y = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ a i = y)) →
      C * F.card ≤ A.card

lemma first_loss (P : ℕ → Prop) {n k x : ℕ} (hx : x < 10 ^ (n + k))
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

lemma missing_block (P : ℕ → Prop) (n k p : ℕ) (hp : p < 10 ^ k)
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

lemma leading_block (P : ℕ → Prop) :
    let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
    let B := fun t => (A t).filter (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d))
    (∀ k : ℕ, 0 < k → ∀ N, ∃ n ≥ N,
      2 * (10 ^ k * (A n).card) < 2 * (A (n + k)).card + (A n).card) →
    (∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (B n).card ≤ (A n).card) →
    ∀ k p : ℕ, 0 < k → p < 10 ^ k → ∀ M, ∃ n ≥ M, ∃ x, P x ∧ x / 10 ^ n = p := by
  intro A B hg hs k p hk hp M
  let D := 10 ^ k
  let t := k * D
  obtain ⟨N, hN⟩ := hs ((2 * D + 1) * t)
  obtain ⟨n, hn, hg'⟩ := hg k hk (max M N)
  refine ⟨n, by omega, ?_⟩
  by_contra bad
  have bound : (A (n + k)).card ≤ (D - 1) * (A n).card + t * (B (n + k)).card :=
    missing_block P n k p hp (fun x hx eq => bad ⟨x, hx, eq⟩)
  have hpos : 0 < D := by unfold D; positivity
  have hmul : (D - 1) * (A n).card + (A n).card = D * (A n).card := by
    rw [← Nat.succ_mul, show (D - 1).succ = D by omega]
  change 2 * (D * (A n).card) < 2 * (A (n + k)).card + (A n).card at hg'
  have small : (A n).card < 2 * (t * (B (n + k)).card) := by omega
  have larger := Nat.mul_lt_mul_of_pos_left small hpos
  have final := hN (n + k) (by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc 2 D, Nat.mul_assoc 2,
    Nat.mul_assoc D] at final
  rw [Nat.mul_left_comm D 2] at larger
  omega

lemma loss_bound (n : ℕ) :
    let vals : ℕ → Prop := fun x => x = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ a i = x
    let A := (Finset.range (10 ^ n)).filter vals
    let L := A.filter fun x => ∃ d : ℕ, x < 10 ^ (d + 1) ∧ ¬ vals (x % 10 ^ d)
    let F := A.filter fun x =>
      ∃ d : ℕ, 10 ^ d ≤ x ∧ x < 10 ^ (d + 1) ∧ 0 < x % 10 ^ d ∧
        ∀ y < x, y % 10 ^ d = x % 10 ^ d → ¬ vals y
    L.card ≤ 10 * F.card := by
  intro vals A L F
  let restore (c : ℕ × ℕ) :=
    let d := Nat.log 10 c.2
    c.2 % 10 ^ d + 10 ^ d * c.1
  let keys := Finset.range 10 ×ˢ F
  have sub : L ⊆ keys.image restore := by
    intro x hx
    obtain ⟨hx, d, upper, miss⟩ := Finset.mem_filter.mp hx
    obtain ⟨xs, hxv⟩ := Finset.mem_filter.mp hx
    have small := Finset.mem_range.mp xs
    have nz : 0 < x % 10 ^ d := Nat.pos_of_ne_zero fun h => miss (Or.inl h)
    let Q := fun y : ℕ => vals y ∧ y % 10 ^ d = x % 10 ^ d
    have ex : ∃ y, Q y := ⟨x, hxv, rfl⟩
    let y := Nat.find ex
    have h : Q y := Nat.find_spec ex
    have le : y ≤ x := Nat.find_min' ex (m := x) ⟨hxv, rfl⟩
    have hi : y < 10 ^ (d + 1) := le.trans_lt upper
    have lo : 10 ^ d ≤ y := by
      by_contra! t
      have e : y = x % 10 ^ d := (Nat.mod_eq_of_lt t).symm.trans h.2
      exact miss (e ▸ h.1)
    have pow : 0 < 10 ^ d := by positivity
    have log : Nat.log 10 y = d :=
      (Nat.log_eq_iff (.inr ⟨by decide, by omega⟩)).mpr ⟨lo, hi⟩
    have sy : y ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (le.trans_lt small), h.1⟩, d, lo, hi, h.2.symm ▸ nz, ?_⟩
      intro z zlt ez vz
      exact zlt.not_ge (Nat.find_min' ex (m := z) ⟨vz, ez.trans h.2⟩)
    have digit : x / 10 ^ d < 10 :=
      (Nat.div_lt_iff_lt_mul pow).mpr (by rwa [← pow_succ'])
    refine Finset.mem_image.mpr ⟨(x / 10 ^ d, y),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr digit, sy⟩, ?_⟩
    change y % 10 ^ (Nat.log 10 y) + 10 ^ (Nat.log 10 y) * (x / 10 ^ d) = x
    rw [log, h.2, Nat.mod_add_div]
  exact (Finset.card_le_card sub).trans
    (Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range]))

lemma growth_from_density (hd : H1) :
    ∀ k : ℕ, 0 < k → ∀ N, ∃ n ≥ N,
      2 * (10 ^ k * ((Finset.range (10 ^ n)).filter fun x => x = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ a i = x).card) <
        2 * ((Finset.range (10 ^ (n + k))).filter fun x => x = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ a i = x).card +
          ((Finset.range (10 ^ n)).filter fun x => x = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ a i = x).card := by
  intro k hk N
  let vals : ℕ → Prop := fun x => x = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ a i = x
  let A := fun t : ℕ => (Finset.range (10 ^ t)).filter vals
  change ∃ n ≥ N, 2 * (10 ^ k * (A n).card) < 2 * (A (n + k)).card + (A n).card
  obtain ⟨C, d, hC, hdens⟩ := hd
  by_contra! bad
  let D : ℝ := 10 ^ k
  have d1 : 1 ≤ D := one_le_pow₀ (by norm_num)
  have dp : 0 < D := by linarith
  let z := (2 * D - 1) / (2 * D)
  have zp : 0 < z := div_pos (by linarith) (by positivity)
  have zm : z < 1 := (div_lt_one (by positivity : (0 : ℝ) < 2 * D)).mpr (by linarith)
  let s := N + 1
  have bound (j : ℕ) :
      ((A (s + k * j)).card : ℝ) ≤ (10 : ℝ) ^ (s + k * j) * z ^ j := by
    induction j with
    | zero =>
      have h : (A s).card ≤ 10 ^ s := by
        simpa [A] using Finset.card_filter_le (Finset.range (10 ^ s)) vals
      simp only [Nat.mul_zero, Nat.add_zero, pow_zero, mul_one]
      exact_mod_cast h
    | succ j ih =>
      let n := s + k * j
      have nn : n ≥ N := by unfold n s; omega
      have b : 2 * ((A (n + k)).card : ℝ) + (A n).card ≤ 2 * (D * (A n).card) := by
        unfold D
        exact_mod_cast bad n nn
      have bz : 2 * D * z = 2 * D - 1 := mul_div_cancel₀ _ (by positivity)
      rw [Nat.mul_succ, ← Nat.add_assoc]
      calc
        ((A (n + k)).card : ℝ) ≤ (D * z) * (A n).card := by
          nlinarith only [b, congrArg (fun r : ℝ => r * (A n).card) bz]
        _ ≤ (D * z) * (10 ^ n * z ^ j) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = 10 ^ (n + k) * z ^ (j + 1) := by rw [pow_add, pow_succ]; unfold D; ring
  let K : ℝ := (C : ℝ) * ((s + k : ℝ) ^ d)
  have lim : Tendsto (fun j : ℕ => K * ((j : ℝ) ^ d * z ^ j)) atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one d zp.le zm).const_mul K
  obtain ⟨j, hj1, hsmall⟩ := ((eventually_ge_atTop 1).and
    (lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
  let m := s + k * j
  have hm1 : 1 ≤ m := by unfold m s; omega
  obtain ⟨S, hSsub, hSbd⟩ := hdens m hm1
  have hS_le : S.card ≤ (A m).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hlt, hv⟩ := hSsub x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hv⟩
  have hlower : (10 : ℝ) ^ m ≤ (C : ℝ) * (m : ℝ) ^ d * ((A m).card : ℝ) := by
    have hnat : 10 ^ m ≤ C * m ^ d * (A m).card :=
      hSbd.trans (Nat.mul_le_mul_left _ hS_le)
    exact_mod_cast hnat
  have hupper : ((A m).card : ℝ) ≤ (10 : ℝ) ^ m * z ^ j := bound j
  have hm_le : (m : ℝ) ≤ (s + k : ℝ) * (j : ℝ) := by
    have hnat : m ≤ (s + k) * j := by
      unfold m
      nlinarith [Nat.le_mul_of_pos_right s (show 0 < j from hj1)]
    exact_mod_cast hnat
  have hres : (10 : ℝ) ^ m < (10 : ℝ) ^ m := by
    calc
      (10 : ℝ) ^ m ≤ (C : ℝ) * (m : ℝ) ^ d * ((A m).card : ℝ) := hlower
      _ ≤ (C : ℝ) * ((s + k : ℝ) * (j : ℝ)) ^ d * ((10 : ℝ) ^ m * z ^ j) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm_le d) (by positivity))
          hupper (by positivity) (by positivity)
      _ = (10 : ℝ) ^ m * (K * ((j : ℝ) ^ d * z ^ j)) := by
        unfold K; rw [mul_pow]; ring
      _ < (10 : ℝ) ^ m := by
        simpa only [mul_one] using
          mul_lt_mul_of_pos_left hsmall (show (0 : ℝ) < (10 : ℝ) ^ m by positivity)
  exact lt_irrefl _ hres

theorem main : H1 → H2 → H3 → OMA.R_oeis_a303462_R1_H2_R2.H2 := by
  intro hd htrim hvan n k hn hlo hhi hrem
  let vals : ℕ → Prop := fun x => x = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ a i = x
  let A := fun t : ℕ => (Finset.range (10 ^ t)).filter vals
  let L := fun t : ℕ => (A t).filter fun x => ∃ d : ℕ, x < 10 ^ (d + 1) ∧ ¬ vals (x % 10 ^ d)
  let F := fun t : ℕ => (A t).filter fun x =>
    ∃ d : ℕ, 10 ^ d ≤ x ∧ x < 10 ^ (d + 1) ∧ 0 < x % 10 ^ d ∧
      ∀ y < x, y % 10 ^ d = x % 10 ^ d → ¬ vals y
  have hsparse : ∀ C : ℕ, ∃ N, ∀ t ≥ N, C * (L t).card ≤ (A t).card := by
    intro C
    by_cases hC0 : C = 0
    · exact ⟨0, fun t _ => by simp [hC0]⟩
    obtain ⟨N, hN⟩ := hvan (C * 10) (by omega)
    refine ⟨N, fun t ht => ?_⟩
    have hF : C * 10 * (F t).card ≤ (A t).card := by
      refine hN t ht (F t) (A t) ?_ ?_
      · intro x; simp [A, vals]
      · intro x; simp [F, A, vals]
    exact (Nat.mul_le_mul_left C (loss_bound t)).trans (by rw [← Nat.mul_assoc]; exact hF)
  let m := a n % 10 ^ k
  have hm : 0 < m := hrem
  let p := 1 + 10 * m
  let kp := (Nat.digits 10 p).length
  have hkp : 0 < kp := List.length_pos_iff.mpr
    (Nat.digits_ne_nil_iff_ne_zero.mpr (by unfold p; omega))
  have hbp : p < 10 ^ kp := Nat.lt_base_pow_length_digits (by decide)
  obtain ⟨t, _, x, hxv, hq⟩ := leading_block vals
    (fun k' hk' N' => by simpa only [vals] using growth_from_density hd k' hk' N')
    (fun C => by simpa only [vals, A, L] using hsparse C) kp p hkp hbp 0
  let z := x % 10 ^ t + 10 ^ t
  have hmodlt : x % 10 ^ t < 10 ^ t := Nat.mod_lt x (by positivity)
  have hzlo : 10 ^ t ≤ z := by unfold z; omega
  have hzhi : z < 10 ^ (t + 1) := by unfold z; rw [pow_succ]; omega
  have hdl : (Nat.digits 10 z).length = t + 1 := by
    have hu := (Nat.digits_length_le_iff (by decide : 1 < 10) z).mpr hzhi
    have hl : ¬ (Nat.digits 10 z).length ≤ t := fun hle =>
      hzlo.not_gt ((Nat.digits_length_le_iff (by decide : 1 < 10) z).mp hle)
    omega
  have hx_eq : x = 10 ^ (Nat.digits 10 z).length * m + z := by
    have he := Nat.mod_add_div x (10 ^ t)
    rw [hq] at he
    rw [hdl, pow_succ]
    unfold z p at *
    linarith
  have hzpos : 0 < z := lt_of_lt_of_le (by positivity) hzlo
  have hm_att : ∃ j : ℕ, 1 ≤ j ∧ a j = m := by
    rcases hxv with rfl | ⟨j, hj, hjeq⟩
    · omega
    · cases j with
      | zero => omega
      | succ j' =>
        obtain ⟨i, _, hi⟩ := htrim m z j' hm hzpos (hjeq.trans hx_eq)
        exact ⟨i + 1, by omega, hi⟩
  obtain ⟨j, hj, hjm⟩ := hm_att
  have hmlt : m < 10 ^ k := Nat.mod_lt (a n) (by positivity)
  refine ⟨j, hj, ?_, ?_⟩
  · rw [hjm]; exact hmlt.trans_le hlo
  · rw [hjm, Nat.mod_eq_of_lt hmlt]

end OMA.R_oeis_a303462_R1_H2_R2_H2_R1
