import OMAReductions.R_oeis_a081169_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a081169.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: @bear20252026 (statement and cycle list)
-- Source: https://oeis.org/A081169
-- Credit: @walterreade (parent reduction)
-- Source: https://lefttosolve.com/r/174910
-- Credit: GPT-6 (descent argument and interval verification)

open OMA.S_oeis_a081169
namespace OrbitCheck81169

-- A successful check witnesses a strict drop. The cutoff of 212
-- applies only to the first drop, and only in the finite range below.
private def drops (bound : ℕ) : ℕ → ℕ → Bool
  | 0, x => Nat.ble (x+1) bound
  | t+1, x => Nat.ble (x+1) bound || drops bound t (tmap x)

private theorem drops_ok (n t x : ℕ) (h : drops n t x = true) :
    ∃ k : ℕ, (tmap^[k]) x < n := by
  induction t generalizing x with
  | zero => exact ⟨0, Nat.le_of_ble_eq_true h⟩
  | succ t ih =>
    rw [drops, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.le_of_ble_eq_true h⟩
    obtain ⟨k, hk⟩ := ih (tmap x) h
    exact ⟨k+1, by rw [Function.iterate_succ_apply]; exact hk⟩

private def Span (a b : ℕ) : Prop :=
  ∀ n : ℕ, a ≤ n → n < b → ∃ k : ℕ, (tmap^[k]) n < n

private def check : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, a => drops a 212 a && check k (a+1)

private theorem checked (a b : ℕ)
    (h : check (b-a) a = true) : Span a b := by
  intro n lo hi
  suffices ∀ t a, a ≤ n → n < a+t → check t a = true → drops n 212 n = true by
    exact drops_ok n 212 n (this (b-a) a lo (by omega) h)
  intro t
  induction t with
  | zero => intro a ha hn; omega
  | succ t ih =>
    intro i hl hn ht
    rw [check, Bool.and_eq_true] at ht
    rcases hl.eq_or_lt with rfl | hlt
    · exact ht.1
    exact ih _ hlt (by omega) ht.2

private theorem combine {a b c : ℕ} (h : Span a b) (g : Span b c) : Span a c := by
  intro n hn hn'
  rcases lt_or_ge n b with hnb | hnb
  · exact h n hn hnb
  · exact g n hnb hn'

private def BoundedOrbit (x : ℕ) := ∃ B : ℕ, ∀ k : ℕ, (tmap^[k]) x ≤ B

private theorem back (t x : ℕ) (h : BoundedOrbit ((tmap^[t]) x)) : BoundedOrbit x := by
  induction t generalizing x with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨B, hb⟩ := ih _ h
    refine ⟨max x B, ?_⟩
    rintro (_|k)
    · exact le_max_left _ _
    rw [Function.iterate_succ_apply]
    exact (hb k).trans (le_max_right _ _)

-- Include the fixed point 0 so that descent needs no extra positivity argument.
private theorem base (n : ℕ) (hn : n < 18) : BoundedOrbit n := by
  let closed := 0 :: loopEntries
  have small : (List.range 18).all (fun i => decide ((tmap^[8]) i ∈ closed)) = true := by
    decide +kernel
  have stable : closed.all (fun i => decide (i ≤ 272 ∧ tmap i ∈ closed)) = true := by
    decide +kernel
  have step (i : ℕ) (hi : i ∈ closed) : i ≤ 272 ∧ tmap i ∈ closed :=
    of_decide_eq_true (List.all_eq_true.mp stable i hi)
  apply back 8
  have all (k : ℕ) : (tmap^[k]) ((tmap^[8]) n) ∈ closed := by
    induction k with
    | zero => exact of_decide_eq_true (List.all_eq_true.mp small n (List.mem_range.mpr hn))
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (step _ ih).2
  exact ⟨272, fun k => (step _ (all k)).1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem descent : Span 18 84001 := by
  have h18 : Span 18 1018 := checked 18 1018 (by decide +kernel)
  have h1018 : Span 1018 2018 := checked 1018 2018 (by decide +kernel)
  have h2018 : Span 2018 3018 := checked 2018 3018 (by decide +kernel)
  have h3018 : Span 3018 4018 := checked 3018 4018 (by decide +kernel)
  have h4018 : Span 4018 5018 := checked 4018 5018 (by decide +kernel)
  have h5018 : Span 5018 6018 := checked 5018 6018 (by decide +kernel)
  have h6018 : Span 6018 7018 := checked 6018 7018 (by decide +kernel)
  have h7018 : Span 7018 8018 := checked 7018 8018 (by decide +kernel)
  have h8018 : Span 8018 9018 := checked 8018 9018 (by decide +kernel)
  have h9018 : Span 9018 10018 := checked 9018 10018 (by decide +kernel)
  have h10018 : Span 10018 11018 := checked 10018 11018 (by decide +kernel)
  have h11018 : Span 11018 12018 := checked 11018 12018 (by decide +kernel)
  have h12018 : Span 12018 13018 := checked 12018 13018 (by decide +kernel)
  have h13018 : Span 13018 14018 := checked 13018 14018 (by decide +kernel)
  have h14018 : Span 14018 15018 := checked 14018 15018 (by decide +kernel)
  have h15018 : Span 15018 16018 := checked 15018 16018 (by decide +kernel)
  have h16018 : Span 16018 17018 := checked 16018 17018 (by decide +kernel)
  have h17018 : Span 17018 18018 := checked 17018 18018 (by decide +kernel)
  have h18018 : Span 18018 19018 := checked 18018 19018 (by decide +kernel)
  have h19018 : Span 19018 20018 := checked 19018 20018 (by decide +kernel)
  have h20018 : Span 20018 21018 := checked 20018 21018 (by decide +kernel)
  have h21018 : Span 21018 22018 := checked 21018 22018 (by decide +kernel)
  have h22018 : Span 22018 23018 := checked 22018 23018 (by decide +kernel)
  have h23018 : Span 23018 24018 := checked 23018 24018 (by decide +kernel)
  have h24018 : Span 24018 25018 := checked 24018 25018 (by decide +kernel)
  have h25018 : Span 25018 26018 := checked 25018 26018 (by decide +kernel)
  have h26018 : Span 26018 27018 := checked 26018 27018 (by decide +kernel)
  have h27018 : Span 27018 28018 := checked 27018 28018 (by decide +kernel)
  have h28018 : Span 28018 29018 := checked 28018 29018 (by decide +kernel)
  have h29018 : Span 29018 30018 := checked 29018 30018 (by decide +kernel)
  have h30018 : Span 30018 31018 := checked 30018 31018 (by decide +kernel)
  have h31018 : Span 31018 32018 := checked 31018 32018 (by decide +kernel)
  have h32018 : Span 32018 33018 := checked 32018 33018 (by decide +kernel)
  have h33018 : Span 33018 34018 := checked 33018 34018 (by decide +kernel)
  have h34018 : Span 34018 35018 := checked 34018 35018 (by decide +kernel)
  have h35018 : Span 35018 36018 := checked 35018 36018 (by decide +kernel)
  have h36018 : Span 36018 37018 := checked 36018 37018 (by decide +kernel)
  have h37018 : Span 37018 38018 := checked 37018 38018 (by decide +kernel)
  have h38018 : Span 38018 39018 := checked 38018 39018 (by decide +kernel)
  have h39018 : Span 39018 40018 := checked 39018 40018 (by decide +kernel)
  have h40018 : Span 40018 41018 := checked 40018 41018 (by decide +kernel)
  have h41018 : Span 41018 42018 := checked 41018 42018 (by decide +kernel)
  have h42018 : Span 42018 43018 := checked 42018 43018 (by decide +kernel)
  have h43018 : Span 43018 44018 := checked 43018 44018 (by decide +kernel)
  have h44018 : Span 44018 45018 := checked 44018 45018 (by decide +kernel)
  have h45018 : Span 45018 46018 := checked 45018 46018 (by decide +kernel)
  have h46018 : Span 46018 47018 := checked 46018 47018 (by decide +kernel)
  have h47018 : Span 47018 48018 := checked 47018 48018 (by decide +kernel)
  have h48018 : Span 48018 49018 := checked 48018 49018 (by decide +kernel)
  have h49018 : Span 49018 50018 := checked 49018 50018 (by decide +kernel)
  have h50018 : Span 50018 51018 := checked 50018 51018 (by decide +kernel)
  have h51018 : Span 51018 52018 := checked 51018 52018 (by decide +kernel)
  have h52018 : Span 52018 53018 := checked 52018 53018 (by decide +kernel)
  have h53018 : Span 53018 54018 := checked 53018 54018 (by decide +kernel)
  have h54018 : Span 54018 55018 := checked 54018 55018 (by decide +kernel)
  have h55018 : Span 55018 56018 := checked 55018 56018 (by decide +kernel)
  have h56018 : Span 56018 57018 := checked 56018 57018 (by decide +kernel)
  have h57018 : Span 57018 58018 := checked 57018 58018 (by decide +kernel)
  have h58018 : Span 58018 59018 := checked 58018 59018 (by decide +kernel)
  have h59018 : Span 59018 60018 := checked 59018 60018 (by decide +kernel)
  have h60018 : Span 60018 61018 := checked 60018 61018 (by decide +kernel)
  have h61018 : Span 61018 62018 := checked 61018 62018 (by decide +kernel)
  have h62018 : Span 62018 63018 := checked 62018 63018 (by decide +kernel)
  have h63018 : Span 63018 64018 := checked 63018 64018 (by decide +kernel)
  have h64018 : Span 64018 65018 := checked 64018 65018 (by decide +kernel)
  have h65018 : Span 65018 66018 := checked 65018 66018 (by decide +kernel)
  have h66018 : Span 66018 67018 := checked 66018 67018 (by decide +kernel)
  have h67018 : Span 67018 68018 := checked 67018 68018 (by decide +kernel)
  have h68018 : Span 68018 69018 := checked 68018 69018 (by decide +kernel)
  have h69018 : Span 69018 70018 := checked 69018 70018 (by decide +kernel)
  have h70018 : Span 70018 71018 := checked 70018 71018 (by decide +kernel)
  have h71018 : Span 71018 72018 := checked 71018 72018 (by decide +kernel)
  have h72018 : Span 72018 73018 := checked 72018 73018 (by decide +kernel)
  have h73018 : Span 73018 74018 := checked 73018 74018 (by decide +kernel)
  have h74018 : Span 74018 75018 := checked 74018 75018 (by decide +kernel)
  have h75018 : Span 75018 76018 := checked 75018 76018 (by decide +kernel)
  have h76018 : Span 76018 77018 := checked 76018 77018 (by decide +kernel)
  have h77018 : Span 77018 78018 := checked 77018 78018 (by decide +kernel)
  have h78018 : Span 78018 79018 := checked 78018 79018 (by decide +kernel)
  have h79018 : Span 79018 80018 := checked 79018 80018 (by decide +kernel)
  have h80018 : Span 80018 81018 := checked 80018 81018 (by decide +kernel)
  have h81018 : Span 81018 82018 := checked 81018 82018 (by decide +kernel)
  have h82018 : Span 82018 83018 := checked 82018 83018 (by decide +kernel)
  have h83018 : Span 83018 84001 := checked 83018 84001 (by decide +kernel)
  exact (combine (combine (combine (combine (combine (combine h18 h1018) (combine h2018 (combine h3018 h4018))) (combine (combine h5018 h6018) (combine h7018 (combine h8018 h9018)))) (combine (combine (combine h10018 h11018) (combine h12018 (combine h13018 h14018))) (combine (combine h15018 (combine h16018 h17018)) (combine h18018 (combine h19018 h20018))))) (combine (combine (combine (combine h21018 h22018) (combine h23018 (combine h24018 h25018))) (combine (combine h26018 h27018) (combine h28018 (combine h29018 h30018)))) (combine (combine (combine h31018 h32018) (combine h33018 (combine h34018 h35018))) (combine (combine h36018 (combine h37018 h38018)) (combine h39018 (combine h40018 h41018)))))) (combine (combine (combine (combine (combine h42018 h43018) (combine h44018 (combine h45018 h46018))) (combine (combine h47018 h48018) (combine h49018 (combine h50018 h51018)))) (combine (combine (combine h52018 h53018) (combine h54018 (combine h55018 h56018))) (combine (combine h57018 (combine h58018 h59018)) (combine h60018 (combine h61018 h62018))))) (combine (combine (combine (combine h63018 h64018) (combine h65018 (combine h66018 h67018))) (combine (combine h68018 h69018) (combine h70018 (combine h71018 h72018)))) (combine (combine (combine h73018 h74018) (combine h75018 (combine h76018 h77018))) (combine (combine h78018 (combine h79018 h80018)) (combine h81018 (combine h82018 h83018)))))))

private theorem proof (n : ℕ) (hn : n < 84001) : BoundedOrbit n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n 18 with h | h
    · exact base n h
    obtain ⟨k, hk⟩ := descent n h hn
    exact back k n (ih _ hk (hk.trans hn))

end OrbitCheck81169

theorem OMA.solution : OMA.R_oeis_a081169_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn _
  exact OrbitCheck81169.proof n (by omega)
