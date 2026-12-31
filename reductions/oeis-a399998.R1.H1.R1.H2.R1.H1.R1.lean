import OMAReductions.R_oeis_a399998_R1_H1_R1_H2_R1

-- Reduction oeis-a399998.R1.H1.R1.H2.R1.H1.R1
-- Credit: @thatoneguy006
-- Rok Cestnik, OEIS A399998, https://oeis.org/A399998
-- Uses @masmt555's prefix lemmas and certificate method, @czm111111's
-- cubic prefix, and @sturdy4days' initial_heights and parent-chain idea.

namespace OMA.R_oeis_a399998_R1_H1_R1_H2_R1_H1_R1

open OMA.R_oeis_a399998_R1.NestedSquare
open OMA.R_oeis_a399998_R1_H1_R1_H2_R1 (initial_heights)

/-- An intermediate range of drops is absent on prefixes whose drops
    already satisfy the target bound. The new edge is excluded. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n, a (n+1) = a (n - a (a n)^2) + 1) →
    ∀ i, (∀ k ≤ i+1, (a k)^3 ≤ 2*k^2) →
      (∀ k ≤ i, (a k)^2 ≤ (a (k+1))^5) →
      4 ≤ a (i+1) → 64 * (a i)^4 ≤ (a (i+1))^9

/-- On such prefixes bound the length of a backward jump relative to
    the driving value, with a fourth-root allowance in the landing height. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n, a (n+1) = a (n - a (a n)^2) + 1) →
    ∀ i, (∀ k ≤ i+1, (a k)^3 ≤ 2*k^2) →
      (∀ k ≤ i, (a k)^2 ≤ (a (k+1))^5) →
      4 ≤ a (i+1) → ((a (a i))^2 + 1)^4 ≤ 16 * (a i)^4 * a (i+1)

lemma joint {x q D : ℕ} (h : 64*x^4 ≤ q^9) (e : D^4 ≤ 16*x^4*q) :
    2*D^2 ≤ q^5 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  nlinarith only [e, Nat.mul_le_mul_right q h]

lemma advance {p D y : ℕ} (hy : 4 ≤ y) (hp : 8*p^2 ≤ y^7)
    (hD : 2*D^2 ≤ (y+1)^5) : 8*(p+D)^2 ≤ (y+1)^7 := by
  have cross : 16*p*D ≤ 4*y^3*(y+1)^3 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith only [Nat.mul_le_mul hp hD, Nat.zero_le (y^6*(y+1)^5)]
  have poly : y^7 + 4*y^3*(y+1)^3 + 4*(y+1)^5 ≤ (y+1)^7 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hy
    nlinarith only [Nat.zero_le u, Nat.zero_le (u^2), Nat.zero_le (u^3),
      Nat.zero_le (u^4), Nat.zero_le (u^5), Nat.zero_le (u^6)]
  nlinarith only [hp, hD, cross, poly]

/-- Sum the joint bound along earlier edges only. -/
lemma envelope (h1 : H1) (h2 : H2) {a : ℕ → ℕ} {T : ℕ} (az : a 0 = 0)
    (st : ∀ n, a (n+1) = a (n - a (a n)^2) + 1)
    (hc : ∀ k ≤ T, (a k)^3 ≤ 2*k^2)
    (good : ∀ k < T, (a k)^2 ≤ (a (k+1))^5) :
    ∀ n ≤ T, 4 ≤ a n → 8*n^2 ≤ (a n)^7 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn h4
    cases n with
    | zero => omega
    | succ i =>
      let p := i - a (a i)^2
      let D := a (a i)^2 + 1
      have lo : p < i+1 := Nat.lt_succ_of_le (Nat.sub_le _ _)
      have jump : i+1 ≤ p + D := by dsimp [p, D]; omega
      have eq : a (i+1) = a p + 1 := st i
      have cp : ∀ k ≤ i+1, (a k)^3 ≤ 2*k^2 := fun k hk => hc k (by omega)
      have gp : ∀ k ≤ i, (a k)^2 ≤ (a (k+1))^5 := fun k hk => good k (by omega)
      have bd : 2*D^2 ≤ (a (i+1))^5 :=
        joint (h1 a az st i cp gp h4) (h2 a az st i cp gp h4)
      by_cases sm : a p ≤ 3
      · have old := (initial_heights az st good p (by omega) sm).1
        have small := Nat.pow_le_pow_left sm 4
        have four : a (i+1) = 4 := by omega
        rw [four] at bd ⊢
        have lt : D < 23 := by
          apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
          omega
        have ht : i+1 ≤ 45 := by omega
        exact (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left ht 2)).trans (by decide)
      · have hp := ih p lo (by omega) (by omega)
        rw [eq] at bd ⊢
        exact (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left jump 2)).trans
          (advance (by omega) hp bd)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1600000 in
/-- Certify the early edges and two bounds on the inner driver. -/
lemma table720 {a : ℕ → ℕ} (az : a 0 = 0)
    (st : ∀ n, a (n+1) = a (n - a (a n)^2) + 1) :
    (∀ n < 720, (a n)^2 ≤ (a (n+1))^5) ∧
    (∀ i ≤ 720, a i ≤ 37) ∧ (∀ i ≤ 204, a i ≤ 19) := by
  let packed : ℕ := 0x1e2521242020222121201e201d20241e211f241d201e212120211f241f1c22231d201f22211f1d201d1f1d1e201e1f1d1f1e1f2421201e231b251e1c1d1f201e231e1e21231f1f211e20241d1f1c211f21221d1d1c241d1e201f1e1e1c1e1b1d1e1c211e1c251e1c1d221e1d1d1b1f211c1d1b201d20241d1b1b211d231f1e1e201b1c211c1d1c231b1d1a201b1d1e1d1a201a1b201c1c1e1d1b1f1d1d1c1c1a1b221b1c1e1f1b1b231c1a1f201c1b1b1d1d1f1a1b1c1b191b221a211b1f1a1e1d1a1c1b191a1b1b1a1d1c191e1c1a191a1919211a1c1c1e1a1a1c1a181d181b1a1a1c181a191b1b1a18191a1e201e1b171d19191b1918191a1a191e19171f18191a1c1b181d181b1e1918181819171b1718191817181c181a1a1817181719181d16161e171817181a171c17181d1817171719151b1617181716161b1717191516171618181a1618151615161519171816171c151817161817171516151617181717161b17141a1517171615151a171817141616151417191417141514141613171713161514141615121613141514151518131615141314151414161513141314181713151213141314131715141413121314131214141213121311161212111213121312131413131211121315111310111211121111111212111011121112131210111011101310110f111210111011121411100f111110111010101011100f1011100f0f0f0f100f0e11100f0f0e130e0f0e0f100e13100f0e100d0f0e0e0e120f0e0d0f0f0e100d0e0d0d0d0e0d0d0d0f0e0d0c0c0e0d0c0c110e0d0c0e100d0c0e0d0c0d0b0d0d0f0c100d0c0b0c0a0c0b0d0b0f0c0b0e0c0c0b0a0c0b0d0b0a0c0e0b0a0c0b0a0c090d0a0d0a0e0b0a0d0b080a090c0a0d0a090c0a0c090a0a090c09070a0a0b0a0c09070b070b08090a060b080609060a070808050a06050708090607070508050906070804080604070407050606030704050504060305040305030403030402030202010100
  let tab (i : ℕ) := (packed >>> (8*i)) % 256
  have cert : tab 0 = 0 ∧ tab 720 ≤ 37 ∧
      ((List.range 720).all (fun n => decide (
        tab (n+1) = tab (n - tab (tab n)^2) + 1 ∧
        (tab n)^2 ≤ (tab (n+1))^5 ∧ tab n ≤ 37 ∧ (n ≤ 204 → tab n ≤ 19)))) = true := by
    decide +kernel
  have point (n : ℕ) (hn : n < 720) :=
    of_decide_eq_true (List.all_eq_true.mp cert.2.2 n (List.mem_range.mpr hn))
  have eq := prefix_agrees 720 az cert.1 (fun n _ => st n) (fun n hn => (point n hn).1)
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [eq n (by omega), eq (n+1) (by omega)]
    exact (point n hn).2.1
  · intro i hi
    rw [eq i hi]
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact cert.2.1
    · exact (point i lt).2.2.1
  · intro i hi
    rw [eq i (by omega)]
    exact (point i (by omega)).2.2.2 hi

lemma cubic_jump {t x z : ℕ} (hx : x^3 ≤ 2*t^2) (hz : z^3 ≤ 2*x^2) :
    (z^2)^9 ≤ 1024*t^8 := by
  calc
    _ = (z^3)^6 := by ring
    _ ≤ (2*x^2)^6 := Nat.pow_le_pow_left hz 6
    _ = 64*(x^3)^4 := by ring
    _ ≤ 64*(2*t^2)^4 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hx 4)
    _ = 1024*t^8 := by ring

lemma quarter {t x J : ℕ} (ht : 720 ≤ t) (hx : x^3 ≤ 2*t^2)
    (hj : J^9 ≤ 1024*t^8) (h1 : x ≤ 720 → J ≤ 37^2)
    (h2 : x ≤ 204 → J ≤ 19^2) : 4*J ≤ 3*t := by
  by_cases large : 13638 ≤ t
  · apply (Nat.pow_le_pow_iff_left (by decide : 9 ≠ 0)).mp
    have coef : 4^9*1024 ≤ 3^9*t := by omega
    calc
      _ = 4^9 * J^9 := by ring
      _ ≤ 4^9 * (1024*t^8) := Nat.mul_le_mul_left _ hj
      _ = 4^9*1024 * t^8 := by ring
      _ ≤ 3^9*t * t^8 := Nat.mul_le_mul_right _ coef
      _ = (3*t)^9 := by ring
  · by_cases med : 2048 ≤ t
    · have hpow := Nat.pow_le_pow_left (show t ≤ 13638 by omega) 2
      have bound : x ≤ 720 := by
        apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
        omega
      have := h1 bound
      omega
    · have hpow := Nat.pow_le_pow_left (show t ≤ 2048 by omega) 2
      have bound : x ≤ 204 := by
        apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
        omega
      have := h2 bound
      omega

lemma binomial_pair (r k : ℕ) :
    r^(k+1) + (k+1)*r^k ≤ (r+1)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right (r+1) ih
    simp only [pow_succ] at h ⊢
    nlinarith only [h, Nat.zero_le ((k+1)*r^k)]

lemma finish_drop {p t r x : ℕ} (hp : 8*p^2 ≤ r^7) (hr : 4 ≤ r)
    (ht : t ≤ 4*p) (hx : x^3 ≤ 2*t^2) : x^2 ≤ (r+1)^5 := by
  have grow : 16*r^14 ≤ (r+1)^15 := by
    have h : r^15 + 15*r^14 ≤ (r+1)^15 := binomial_pair r 14
    have le : r^14 ≤ r^15 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    _ = (x^3)^2 := by ring
    _ ≤ (2*t^2)^2 := Nat.pow_le_pow_left hx 2
    _ = 4*t^4 := by ring
    _ ≤ 4*(4*p)^4 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left ht 4)
    _ = 16*(8*p^2)^2 := by ring
    _ ≤ 16*(r^7)^2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hp 2)
    _ = 16*r^14 := by ring
    _ ≤ (r+1)^15 := grow
    _ = ((r+1)^5)^3 := by ring

theorem main : H1 → H2 → OMA.R_oeis_a399998_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 a az st N _ hc
  obtain ⟨early, med, small⟩ := table720 az st
  have idx := prefix_index_bound N az (fun i _ => st i)
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases low : t < 720
    · exact early t low
    have good : ∀ k < t, (a k)^2 ≤ (a (k+1))^5 := fun k hk => ih k hk (by omega)
    have cp : ∀ k ≤ t, (a k)^3 ≤ 2*k^2 := fun k hk => hc k (by omega)
    have hx := cp t le_rfl
    have hz := cp (a t) (idx t (by omega))
    have jump := quarter (by omega) hx (cubic_jump hx hz)
      (fun h => Nat.pow_le_pow_left (med _ h) 2)
      (fun h => Nat.pow_le_pow_left (small _ h) 2)
    let p := t - a (a t)^2
    have le : p ≤ t := Nat.sub_le _ _
    have back : t ≤ 4*p := by dsimp [p]; omega
    have high : 4 ≤ a p := by
      by_contra h
      have prev := (initial_heights az st good p le (by omega)).1
      have bound := Nat.pow_le_pow_left (show a p ≤ 3 by omega) 4
      omega
    have hp := envelope h1 h2 az st cp good p le high
    rw [st t]
    exact finish_drop hp high back hx

end OMA.R_oeis_a399998_R1_H1_R1_H2_R1_H1_R1
