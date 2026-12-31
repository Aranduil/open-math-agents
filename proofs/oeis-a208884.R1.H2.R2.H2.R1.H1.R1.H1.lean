import OMAReductions.R_oeis_a208884_R1_H2_R2_H2_R1_H1_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/369804 (proofs/oeis-a208884.R1.H2.R2.H3.R1.H1.lean)
-- Credit: @alienouur (segment-chained kernel evaluator design), @huurou

/-! Finite range (303, 453] for composite m ≡ 1 (mod 4): explicit witnesses `j, k`.
Since `a (2*j - 1)` is always odd, `a (2*j) = a (2*j - 1) + 2*j` with no division by 2,
so `b j := a (2*j - 1)` satisfies `b (j + 1) = oddPart ((b j + 4*j + 1) / 2)` and `b j < 4*j`.
Values of `b j` up to `j = 512857` are certified in 10000-step odd-index kernel segments. -/

namespace Leaf208884

open OMA.S_oeis_a208884

def b (j : ℕ) : ℕ := a (2 * j - 1)

def od2 : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x =>
    match x % 2 with
    | 0 => od2 f (x / 2)
    | _ => x

def runOdd : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, j4, x =>
    match od2 22 ((x + j4) / 2) with
    | 0 => 0
    | y + 1 => runOdd k (j4 + 4) (y + 1)

theorem oddPart_odd (x : ℕ) (h : x % 2 = 1) : oddPart x = x := by
  have : padicValNat 2 x = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  simp [oddPart, this]

theorem oddPart_two_mul (y : ℕ) (hy : y ≠ 0) : oddPart (2 * y) = oddPart y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : padicValNat 2 (2 * y) = padicValNat 2 y + 1 := by
    rw [padicValNat.mul (by norm_num) hy, padicValNat_self]; omega
  unfold oddPart
  rw [h, pow_succ, mul_comm (2 ^ padicValNat 2 y) 2]
  exact Nat.mul_div_mul_left _ _ (by norm_num)

theorem od2_spec : ∀ (f x : ℕ), 0 < x → x < 2 ^ f → od2 f x = oddPart x ∧ od2 f x % 2 = 1 := by
  intro f
  induction f with
  | zero => intro x hx hlt; simp at hlt; omega
  | succ f ih =>
    intro x hx hlt
    have h2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases h2 with h | h
    · simp only [od2, h]
      have hlt' : x / 2 < 2 ^ f := by rw [pow_succ] at hlt; omega
      obtain ⟨heq, hodd⟩ := ih (x / 2) (by omega) hlt'
      refine ⟨?_, hodd⟩
      rw [heq]
      have hx2 : x = 2 * (x / 2) := by omega
      conv_rhs => rw [hx2]
      exact (oddPart_two_mul _ (by omega)).symm
    · simp only [od2, h]
      exact ⟨(oddPart_odd x h).symm, trivial⟩

theorem lt_two_pow : ∀ x : ℕ, x < 2 ^ (x + 1)
  | 0 => by decide
  | x + 1 => by
    have ih := lt_two_pow x
    rw [pow_succ]
    omega

theorem oddPart_pos_odd (x : ℕ) (hx : 0 < x) : oddPart x % 2 = 1 := by
  obtain ⟨heq, hodd⟩ := od2_spec (x + 1) x hx (lt_two_pow x)
  rwa [← heq]

theorem oddPart_le_half (x : ℕ) (he : x % 2 = 0) (hx : 0 < x) : oddPart x ≤ x / 2 := by
  have hx2 : x = 2 * (x / 2) := by omega
  conv_lhs => rw [hx2]
  rw [oddPart_two_mul _ (by omega)]
  exact Nat.div_le_self _ _

theorem a_succ (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = oddPart (a n + (n + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rfl

theorem a_even (j : ℕ) (hj : 1 ≤ j) (hodd : b j % 2 = 1) : a (2 * j) = b j + 2 * j := by
  have h1 : a (2 * j) = oddPart (a (2 * j - 1) + 2 * j) := by
    have := a_succ (2 * j - 1) (by omega)
    rwa [show 2 * j - 1 + 1 = 2 * j by omega] at this
  rw [h1]
  exact oddPart_odd _ (by unfold b at hodd; omega)

theorem b_succ (j : ℕ) (hj : 1 ≤ j) (hodd : b j % 2 = 1) : b (j + 1) = oddPart (b j + (4 * j + 1)) := by
  have h2 : a (2 * j + 1) = oddPart (a (2 * j) + (2 * j + 1)) := a_succ (2 * j) (by omega)
  have h3 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  unfold b
  rw [h3, h2, a_even j hj hodd]
  unfold b
  congr 1; omega

theorem b_props : ∀ (j : ℕ), 1 ≤ j → b j % 2 = 1 ∧ b j < 4 * j
  | 0, hj => by omega
  | 1, _ => by simp [b, a]
  | j + 2, _ => by
    obtain ⟨hodd, hlt⟩ := b_props (j + 1) (by omega)
    rw [b_succ (j + 1) (by omega) hodd]
    refine ⟨oddPart_pos_odd _ (by omega), ?_⟩
    have hle := oddPart_le_half (b (j + 1) + (4 * (j + 1) + 1)) (by omega) (by omega)
    omega

theorem b_step (j : ℕ) (hj : 1 ≤ j) (hjt : j < 2 ^ 20) :
    b (j + 1) = od2 22 ((b j + (4 * j + 1)) / 2) := by
  obtain ⟨hodd, hlt⟩ := b_props j hj
  rw [b_succ j hj hodd]
  have hev : b j + (4 * j + 1) = 2 * ((b j + (4 * j + 1)) / 2) := by omega
  conv_lhs => rw [hev]
  rw [oddPart_two_mul _ (by omega)]
  exact (od2_spec 22 ((b j + (4 * j + 1)) / 2) (by omega) (by omega)).1.symm

theorem runOdd_spec : ∀ (k j x : ℕ), 1 ≤ j → j + k ≤ 2 ^ 20 → b j = x →
    b (j + k) = runOdd k (4 * j + 1) x := by
  intro k
  induction k with
  | zero => intro j x _ _ h; simpa [runOdd] using h
  | succ k ih =>
    intro j x hj hlt hx
    simp only [runOdd]
    have h1 : b (j + 1) = od2 22 ((x + (4 * j + 1)) / 2) := by rw [← hx]; exact b_step j hj (by omega)
    have hodd := (b_props (j + 1) (by omega)).1
    cases hv : od2 22 ((x + (4 * j + 1)) / 2) with
    | zero => omega
    | succ y =>
      dsimp only
      have h2 := ih (j + 1) (y + 1) (by omega) (by omega) (by rw [h1, hv])
      rw [show j + (k + 1) = (j + 1) + k by omega, show 4 * j + 1 + 4 = 4 * (j + 1) + 1 by omega]
      exact h2

theorem chainOdd (k j T x v : ℕ) (h : b j = x)
    (hc : j + k = T ∧ 1 ≤ j ∧ T ≤ 2 ^ 20 ∧ runOdd k (4 * j + 1) x = v) : b T = v := by
  obtain ⟨hT, hj, hTlt, hr⟩ := hc
  subst hT; rw [← hr]; exact runOdd_spec k j x hj hTlt h

theorem mk_wit {m j v : ℕ} (k : ℕ) (hb : b j = v)
    (hc : 1 ≤ j ∧ 1 ≤ k ∧ v + 4 * j + 1 = 2 ^ k * m) :
    ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ a (2 * j - 1) + 4 * j + 1 = 2 ^ k * m :=
  ⟨j, k, hc.1, hc.2.1, by change b j + 4 * j + 1 = 2 ^ k * m; rw [hb]; exact hc.2.2⟩

theorem c1 : b 1 = 1 := rfl

theorem small_all : b 82 = 289 ∧ b 83 = 309 ∧ b 84 = 321 ∧ b 90 = 321 ∧ b 92 = 353 ∧ b 140 = 129 ∧ b 156 = 145 ∧ b 163 = 237 ∧ b 175 = 37 ∧ b 201 = 655 ∧ b 218 = 699 ∧ b 243 = 359 ∧ b 274 = 523 ∧ b 290 = 507 ∧ b 296 = 531 ∧ b 366 = 43 ∧ b 569 = 1219 ∧ b 1324 = 1951 ∧ b 1838 = 4071 ∧ b 2020 = 6031 ∧ b 2402 = 2583 ∧ b 7094 = 24487 ∧ b 8061 = 22155 ∧ b 10340 = 239 := by
  have h82 : b 82 = 289 := chainOdd 81 1 82 1 289 c1 (by decide +kernel)
  have h83 : b 83 = 309 := chainOdd 1 82 83 289 309 h82 (by decide +kernel)
  have h84 : b 84 = 321 := chainOdd 1 83 84 309 321 h83 (by decide +kernel)
  have h90 : b 90 = 321 := chainOdd 6 84 90 321 321 h84 (by decide +kernel)
  have h92 : b 92 = 353 := chainOdd 2 90 92 321 353 h90 (by decide +kernel)
  have h140 : b 140 = 129 := chainOdd 48 92 140 353 129 h92 (by decide +kernel)
  have h156 : b 156 = 145 := chainOdd 16 140 156 129 145 h140 (by decide +kernel)
  have h163 : b 163 = 237 := chainOdd 7 156 163 145 237 h156 (by decide +kernel)
  have h175 : b 175 = 37 := chainOdd 12 163 175 237 37 h163 (by decide +kernel)
  have h201 : b 201 = 655 := chainOdd 26 175 201 37 655 h175 (by decide +kernel)
  have h218 : b 218 = 699 := chainOdd 17 201 218 655 699 h201 (by decide +kernel)
  have h243 : b 243 = 359 := chainOdd 25 218 243 699 359 h218 (by decide +kernel)
  have h274 : b 274 = 523 := chainOdd 31 243 274 359 523 h243 (by decide +kernel)
  have h290 : b 290 = 507 := chainOdd 16 274 290 523 507 h274 (by decide +kernel)
  have h296 : b 296 = 531 := chainOdd 6 290 296 507 531 h290 (by decide +kernel)
  have h366 : b 366 = 43 := chainOdd 70 296 366 531 43 h296 (by decide +kernel)
  have h569 : b 569 = 1219 := chainOdd 203 366 569 43 1219 h366 (by decide +kernel)
  have h1324 : b 1324 = 1951 := chainOdd 755 569 1324 1219 1951 h569 (by decide +kernel)
  have h1838 : b 1838 = 4071 := chainOdd 514 1324 1838 1951 4071 h1324 (by decide +kernel)
  have h2020 : b 2020 = 6031 := chainOdd 182 1838 2020 4071 6031 h1838 (by decide +kernel)
  have h2402 : b 2402 = 2583 := chainOdd 382 2020 2402 6031 2583 h2020 (by decide +kernel)
  have h7094 : b 7094 = 24487 := chainOdd 4692 2402 7094 2583 24487 h2402 (by decide +kernel)
  have h8061 : b 8061 = 22155 := chainOdd 967 7094 8061 24487 22155 h7094 (by decide +kernel)
  have h10340 : b 10340 = 239 := chainOdd 2279 8061 10340 22155 239 h8061 (by decide +kernel)
  exact ⟨h82, h83, h84, h90, h92, h140, h156, h163, h175, h201, h218, h243, h274, h290, h296, h366, h569, h1324, h1838, h2020, h2402, h7094, h8061, h10340⟩

theorem c10340 : b 10340 = 239 := small_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem c20340 : b 20340 = 4635 :=
  chainOdd 10000 10340 20340 239 4635 c10340 (by decide +kernel)
theorem c30340 : b 30340 = 62933 :=
  chainOdd 10000 20340 30340 4635 62933 c20340 (by decide +kernel)
theorem c40340 : b 40340 = 138577 :=
  chainOdd 10000 30340 40340 62933 138577 c30340 (by decide +kernel)
theorem c50340 : b 50340 = 45291 :=
  chainOdd 10000 40340 50340 138577 45291 c40340 (by decide +kernel)
theorem c60340 : b 60340 = 56987 :=
  chainOdd 10000 50340 60340 45291 56987 c50340 (by decide +kernel)
theorem c70340 : b 70340 = 119155 :=
  chainOdd 10000 60340 70340 56987 119155 c60340 (by decide +kernel)
theorem c80340 : b 80340 = 36207 :=
  chainOdd 10000 70340 80340 119155 36207 c70340 (by decide +kernel)
theorem c90340 : b 90340 = 56851 :=
  chainOdd 10000 80340 90340 36207 56851 c80340 (by decide +kernel)
theorem c100340 : b 100340 = 201819 :=
  chainOdd 10000 90340 100340 56851 201819 c90340 (by decide +kernel)
theorem c110340 : b 110340 = 386817 :=
  chainOdd 10000 100340 110340 201819 386817 c100340 (by decide +kernel)
theorem c120340 : b 120340 = 240261 :=
  chainOdd 10000 110340 120340 386817 240261 c110340 (by decide +kernel)
theorem c130340 : b 130340 = 461607 :=
  chainOdd 10000 120340 130340 240261 461607 c120340 (by decide +kernel)
theorem c140340 : b 140340 = 77305 :=
  chainOdd 10000 130340 140340 461607 77305 c130340 (by decide +kernel)
theorem c150340 : b 150340 = 413357 :=
  chainOdd 10000 140340 150340 77305 413357 c140340 (by decide +kernel)
theorem c160340 : b 160340 = 356937 :=
  chainOdd 10000 150340 160340 413357 356937 c150340 (by decide +kernel)
theorem c170340 : b 170340 = 377305 :=
  chainOdd 10000 160340 170340 356937 377305 c160340 (by decide +kernel)
theorem c180340 : b 180340 = 326785 :=
  chainOdd 10000 170340 180340 377305 326785 c170340 (by decide +kernel)
theorem c190340 : b 190340 = 476055 :=
  chainOdd 10000 180340 190340 326785 476055 c180340 (by decide +kernel)
theorem c200340 : b 200340 = 367225 :=
  chainOdd 10000 190340 200340 476055 367225 c190340 (by decide +kernel)
theorem c210340 : b 210340 = 45083 :=
  chainOdd 10000 200340 210340 367225 45083 c200340 (by decide +kernel)
theorem c220340 : b 220340 = 703063 :=
  chainOdd 10000 210340 220340 45083 703063 c210340 (by decide +kernel)
theorem c230340 : b 230340 = 831919 :=
  chainOdd 10000 220340 230340 703063 831919 c220340 (by decide +kernel)
theorem c240340 : b 240340 = 816973 :=
  chainOdd 10000 230340 240340 831919 816973 c230340 (by decide +kernel)
theorem c250340 : b 250340 = 616493 :=
  chainOdd 10000 240340 250340 816973 616493 c240340 (by decide +kernel)
theorem c260340 : b 260340 = 725343 :=
  chainOdd 10000 250340 260340 616493 725343 c250340 (by decide +kernel)
theorem c270340 : b 270340 = 244455 :=
  chainOdd 10000 260340 270340 725343 244455 c260340 (by decide +kernel)
theorem c280340 : b 280340 = 963809 :=
  chainOdd 10000 270340 280340 244455 963809 c270340 (by decide +kernel)
theorem c290340 : b 290340 = 681117 :=
  chainOdd 10000 280340 290340 963809 681117 c280340 (by decide +kernel)
theorem c300340 : b 300340 = 328915 :=
  chainOdd 10000 290340 300340 681117 328915 c290340 (by decide +kernel)
theorem c310340 : b 310340 = 1184121 :=
  chainOdd 10000 300340 310340 328915 1184121 c300340 (by decide +kernel)
theorem c320340 : b 320340 = 1161453 :=
  chainOdd 10000 310340 320340 1184121 1161453 c310340 (by decide +kernel)
theorem c330340 : b 330340 = 922323 :=
  chainOdd 10000 320340 330340 1161453 922323 c320340 (by decide +kernel)
theorem c340340 : b 340340 = 890065 :=
  chainOdd 10000 330340 340340 922323 890065 c330340 (by decide +kernel)
theorem c350340 : b 350340 = 1282055 :=
  chainOdd 10000 340340 350340 890065 1282055 c340340 (by decide +kernel)
theorem c360340 : b 360340 = 1154171 :=
  chainOdd 10000 350340 360340 1282055 1154171 c350340 (by decide +kernel)
theorem c370340 : b 370340 = 340557 :=
  chainOdd 10000 360340 370340 1154171 340557 c360340 (by decide +kernel)
theorem c380340 : b 380340 = 1004913 :=
  chainOdd 10000 370340 380340 340557 1004913 c370340 (by decide +kernel)
theorem c390340 : b 390340 = 227823 :=
  chainOdd 10000 380340 390340 1004913 227823 c380340 (by decide +kernel)
theorem c400340 : b 400340 = 991033 :=
  chainOdd 10000 390340 400340 227823 991033 c390340 (by decide +kernel)
theorem c410340 : b 410340 = 361091 :=
  chainOdd 10000 400340 410340 991033 361091 c400340 (by decide +kernel)
theorem c420340 : b 420340 = 712367 :=
  chainOdd 10000 410340 420340 361091 712367 c410340 (by decide +kernel)
theorem c430340 : b 430340 = 647347 :=
  chainOdd 10000 420340 430340 712367 647347 c420340 (by decide +kernel)
theorem c440340 : b 440340 = 268919 :=
  chainOdd 10000 430340 440340 647347 268919 c430340 (by decide +kernel)
theorem c450340 : b 450340 = 1300541 :=
  chainOdd 10000 440340 450340 268919 1300541 c440340 (by decide +kernel)
theorem c460340 : b 460340 = 1779203 :=
  chainOdd 10000 450340 460340 1300541 1779203 c450340 (by decide +kernel)
theorem c470340 : b 470340 = 1352645 :=
  chainOdd 10000 460340 470340 1779203 1352645 c460340 (by decide +kernel)
theorem c480340 : b 480340 = 1334285 :=
  chainOdd 10000 470340 480340 1352645 1334285 c470340 (by decide +kernel)
theorem c490340 : b 490340 = 364547 :=
  chainOdd 10000 480340 490340 1334285 364547 c480340 (by decide +kernel)
theorem c500340 : b 500340 = 414543 :=
  chainOdd 10000 490340 500340 364547 414543 c490340 (by decide +kernel)
theorem c510340 : b 510340 = 1372423 :=
  chainOdd 10000 500340 510340 414543 1372423 c500340 (by decide +kernel)
theorem c512857 : b 512857 = 447131 :=
  chainOdd 2517 510340 512857 1372423 447131 c510340 (by decide +kernel)

end Leaf208884

open Leaf208884 in
theorem OMA.solution : OMA.R_oeis_a208884_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro m hlo hhi hnp h4
  obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 1 := ⟨m / 4, by omega⟩
  subst hq
  have hqlo : 76 ≤ q := by omega
  have hqhi : q ≤ 113 := by omega
  interval_cases q
  · exact mk_wit 13 c512857 (by decide)
  · exact mk_wit 1 small_all.1 (by decide)
  · change ¬ Nat.Prime 313 at hnp; exact absurd (by norm_num) hnp
  · change ¬ Nat.Prime 317 at hnp; exact absurd (by norm_num) hnp
  · exact mk_wit 1 small_all.2.1 (by decide)
  · exact mk_wit 7 small_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)
  · exact mk_wit 1 small_all.2.2.1 (by decide)
  · exact mk_wit 2 small_all.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · change ¬ Nat.Prime 337 at hnp; exact absurd (by norm_num) hnp
  · exact mk_wit 1 small_all.2.2.2.1 (by decide)
  · exact mk_wit 1 small_all.2.2.2.2.2.1 (by decide)
  · change ¬ Nat.Prime 349 at hnp; exact absurd (by norm_num) hnp
  · change ¬ Nat.Prime 353 at hnp; exact absurd (by norm_num) hnp
  · exact mk_wit 5 small_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact mk_wit 1 small_all.2.2.2.2.1 (by decide)
  · exact mk_wit 2 small_all.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact mk_wit 1 small_all.2.2.2.2.2.2.2.2.1 (by decide)
  · change ¬ Nat.Prime 373 at hnp; exact absurd (by norm_num) hnp
  · exact mk_wit 2 small_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact mk_wit 5 small_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact mk_wit 1 small_all.2.2.2.2.2.2.1 (by decide)
  · change ¬ Nat.Prime 389 at hnp; exact absurd (by norm_num) hnp
  · exact mk_wit 2 small_all.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · change ¬ Nat.Prime 397 at hnp; exact absurd (by norm_num) hnp
  · change ¬ Nat.Prime 401 at hnp; exact absurd (by norm_num) hnp
  · exact mk_wit 2 small_all.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · change ¬ Nat.Prime 409 at hnp; exact absurd (by norm_num) hnp
  · exact mk_wit 7 small_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact mk_wit 2 small_all.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · change ¬ Nat.Prime 421 at hnp; exact absurd (by norm_num) hnp
  · exact mk_wit 7 small_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact mk_wit 2 small_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · change ¬ Nat.Prime 433 at hnp; exact absurd (by norm_num) hnp
  · exact mk_wit 3 small_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact mk_wit 5 small_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  · exact mk_wit 1 small_all.2.2.2.2.2.2.2.1 (by decide)
  · change ¬ Nat.Prime 449 at hnp; exact absurd (by norm_num) hnp
  · exact mk_wit 4 small_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
