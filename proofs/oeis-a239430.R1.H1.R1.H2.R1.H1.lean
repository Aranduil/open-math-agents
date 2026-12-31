import OMAReductions.R_oeis_a239430_R1_H1_R1_H2_R1

-- Credit: @vavo

-- Trial division adapted from @jmillertasirio (#380839).
namespace PrimeSteps

def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => if n < d * d then true else (n % d != 0) && td n f (d + 1)

def pc (n : ℕ) : Bool := decide (2 ≤ n) && td n n 2

theorem td_sound (n : ℕ) : ∀ f d, td n f d = true →
    ∀ m, d ≤ m → m < d + f → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d _ m h1 h2; omega
  | succ f ih =>
    intro d h m hdm hm hmm hdvd
    simp only [td] at h
    split_ifs at h with hlt
    · exact lt_irrefl _ (lt_of_lt_of_le hlt ((Nat.mul_le_mul hdm hdm).trans hmm))
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdm with rfl | hlt'
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 m hlt' (by omega) hmm hdvd

theorem td_complete (n : ℕ) : ∀ f d, (∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) → td n f d = true := by
  intro f
  induction f with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d h
    simp only [td]
    split_ifs with hlt
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨fun h0 => h d le_rfl (not_lt.1 hlt) (Nat.dvd_of_mod_eq_zero h0),
        ih (d + 1) (fun m hm => h m (by omega))⟩

theorem pc_iff (n : ℕ) : pc n = true ↔ Nat.Prime n := by
  unfold pc
  rw [Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨h2, ht⟩
    by_contra hnp
    have hmf := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hle := Nat.minFac_le (by omega : 0 < n)
    rw [pow_two] at hsq
    exact td_sound n n 2 ht n.minFac hmf.two_le (by omega) hsq (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, td_complete n n 2 (fun m hm hmm hdvd => ?_)⟩
    rcases (Nat.dvd_prime hp).1 hdvd with rfl | rfl
    · omega
    · have := hp.two_le
      nlinarith

def W : Array (ℕ × ℕ) := #[(30, 31), (32, 33), (51, 53), (51, 53), (53, 55), (55, 59), (59, 60), (16, 0), (51, 56), (51, 53), (51, 53), (53, 55), (55, 56), (56, 59), (59, 60), (60, 65), (64, 65), (64, 65), (67, 68), (51, 68), (51, 53), (51, 53), (51, 53), (53, 55), (51, 55), (53, 56), (55, 59), (56, 60), (59, 65), (60, 64), (67, 73), (64, 65), (67, 73), (68, 73), (74, 98), (73, 103), (74, 103), (87, 88), (87, 88), (87, 90), (87, 112), (88, 96), (87, 90), (88, 97), (90, 97), (96, 97), (98, 103), (96, 97), (98, 103), (104, 105), (103, 107), (104, 105), (14, 0), (108, 112), (114, 121), (112, 121), (114, 121), (121, 123), (122, 123), (121, 124), (88, 122), (87, 88), (88, 90), (90, 128), (96, 131), (96, 98), (96, 97), (98, 166), (97, 104), (103, 104), (104, 105), (103, 107), (105, 108), (107, 112), (112, 114), (114, 159)]
def C : Array ℕ := #[0, 0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 27, 27, 27, 27, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 44, 44, 44, 44, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 49, 49, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 52, 52, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 56, 57, 57, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 67, 67, 67, 67, 67, 67, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 69, 69, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 72, 72, 72, 72, 72, 72, 72, 72, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 76, 76, 76, 76, 76, 76, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78]

def count (n : ℕ) := C.getD n 0

set_option maxRecDepth 8192 in
private theorem steps : (List.range 401).all (fun i =>
    decide (count (i+1) = count i + if pc i then 1 else 0)) = true := by decide +kernel

theorem count_eq (n : ℕ) (hn : n ≤ 401) : count n = Nat.count Nat.Prime n := by
  induction n with
  | zero => rw [Nat.count_zero]; decide +kernel
  | succ n ih =>
    have step := List.all_eq_true.mp steps n (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq, pc_iff] at step
    rw [Nat.count_succ, step, ih (by omega)]


open OMA.S_oeis_a239430

def val (k : ℕ) := count (2*k+1) - count (k+1)

theorem val_eq (k : ℕ) (hk : k ≤ 200) : val k = intervalCount k := by
  unfold val
  rw [count_eq _ (by omega), count_eq _ (by omega)]
  rfl

def good (n k : ℕ) : Bool :=
  let t := val (n-k)
  decide (0 < k) && decide (k < n) && pc (val k) && decide (t = t.sqrt * t.sqrt)

theorem sound {n k : ℕ} (hi : n ≤ 200) (h : good n k = true) :
    0 < k ∧ k < n ∧ (intervalCount k).Prime ∧ IsSquare (intervalCount (n-k)) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨pos, lt⟩, hp⟩, hs⟩ := h
  rw [← val_eq k (by omega), ← val_eq (n-k) (by omega)]
  exact ⟨pos, lt, (pc_iff _).mp hp, ⟨_, hs⟩⟩

def check : Bool := (List.range 76).all fun i =>
  let n := 50 + 2*i
  let uv := W.getD i (0,0)
  let u := uv.1
  let v := uv.2
  good n u && (decide (2*u < n) ||
    (decide (u < v) && decide (n < 2*u) && good n v))

set_option maxRecDepth 8192 in
theorem verified : check = true := by decide +kernel

end PrimeSteps

open PrimeSteps in
theorem OMA.solution : OMA.R_oeis_a239430_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi even none
  obtain ⟨m, hm⟩ := even
  have eq : 50 + 2*(m-25) = n := by omega
  have h := verified
  unfold check at h
  have t := List.all_eq_true.mp h (m-25) (List.mem_range.mpr (by omega))
  simp only [eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at t
  obtain ⟨hu, hlow | ⟨⟨lt, hhigh⟩, hv⟩⟩ := t
  · exact (none _ ⟨hlow, sound hi hu⟩).elim
  · exact ⟨_, _, lt, ⟨hhigh, sound hi hu⟩, ⟨by omega, sound hi hv⟩⟩
