import OMAReductions.R_mo_30590_R1_H2_R1

-- Reduction mo-30590.R1.H2.R1.H2.R1 of step mo-30590.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
# Two candidate starts per width for prime-counting subadditivity

A sliding sieve modulo 2310 proves the inequality for widths 135 through 186
at every start. For a shortest failure, choose the earliest start n. Deleting
one point shows that there is exactly one excess prime and that both ends
are prime. Deleting any two end segments gives strict constraints on their
combined population. Shifting left gives another family of strict constraints.

The bounded sieve H1 only needs widths two below a prime. H2 is a one-variable
bound used near the diagonal. For H3, let R count the positions coprime to 30
in the translated window and let C count the composite ones among them.
For prime endpoints, the possible values of R are confined to two adjacent
integers. For each such threshold k, first minimize C over all windows with
R at least k, then take the earliest start attaining the minimum. The proof
shows that a first failure must be precisely one of these two starts.
This limits their number but gives no effective upper bound for their size.
All three hypotheses remain to be proved.
-/

namespace OMA.R_mo_30590_R1_H2_R1_H2_R1

/-- Finite sieve only at widths two below a prime. For a putative set of
π(w)+1 positions, larger primes automatically miss some residue class.
Gordon and Rodemich, Dense Admissible Sets, Section 3, report this range.
Their computation is motivation only. A Lean certificate is still required. -/
def H1 : Prop :=
  ∀ w : ℕ, 187 ≤ w → w ≤ 1731 → (w+2).Prime →
    let d := (Nat.primeCounting w + 1).factorial
    ∀ r : ℕ, r < d → d.Coprime (r+1) →
      Nat.count (fun i => d.Coprime (r+1+i)) w ≤ Nat.primeCounting w

/-- A one-variable estimate near the diagonal, with room for a short shift. -/
def H2 : Prop :=
  ∀ m : ℕ, 1731 < m →
    Nat.primeCounting (2*m + m / Nat.log 2 m) ≤ 2 * Nat.primeCounting m

/-- For each width and each of two thresholds, minimize the number of composite
survivors, breaking ties by the earliest start. Only test the unique minimizer
when both extremes are prime and all the trimming and translation tests hold. -/
def H3 : Prop :=
  ∀ m b : ℕ, 1731 < m → m % 2 = 1 → ¬m.Prime → b ≤ 1 →
    (m % 30 = 21 → Nat.primeCounting m - Nat.primeCounting (m-11) ≤ 2) →
    let k := (8*m+18)/30 + b
    let R (x : ℕ) := Nat.count (fun i => Nat.Coprime 30 (x+1+i)) m
    let C (x : ℕ) := Nat.count (fun i =>
      Nat.Coprime 30 (x+1+i) ∧ (x+1+i).minFac ^ 2 ≤ x+1+i) m
    let best (x : ℕ) := m ≤ x ∧ k ≤ R x ∧
      ∀ a, m ≤ a → k ≤ R a → C x ≤ C a ∧ (C a = C x → x ≤ a)
    let P := Nat.primeCounting
    ∀ n : ℕ, (∀ x, best x ↔ x = n) → m + m / Nat.log 2 m < n →
      R n = k → (n+1).Prime → (n+m).Prime →
      (∀ a b : ℕ, 0 < a+b → a+b+135 ≤ m →
        P m - P (m-(a+b)) < P (n+a) - P n + (P (n+m) - P (n+m-b))) →
      (∀ h : ℕ, 0 < h → m+h ≤ n → P n - P (n-h) < P (n+m) - P (n+m-h)) →
      k - P m ≤ C n

open Nat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/proofs/mo-30590.R1.H2.R2.H1.lean#L227-L229 (via LTS Wiki, @a458312)
private lemma pc_step (v : ℕ) :
    primeCounting (v+1) = primeCounting v + if (v+1).Prime then 1 else 0 :=
  Nat.count_succ Nat.Prime (v+1)

private lemma minimal_window
    (hex : ∃ m n : ℕ, 135 ≤ m ∧ m ≤ n ∧ primeCounting m + primeCounting n < primeCounting (m+n)) :
    ∃ m n : ℕ, 135 ≤ m ∧ m ≤ n ∧ primeCounting m + primeCounting n < primeCounting (m+n) ∧
      (∀ t a : ℕ, 135 ≤ t → t < m → t ≤ a →
        primeCounting (a+t) ≤ primeCounting a + primeCounting t) ∧
      (∀ a : ℕ, m ≤ a → a < n → primeCounting (a+m) ≤ primeCounting a + primeCounting m) := by
  classical
  let m := Nat.find hex
  have hn : ∃ n : ℕ, 135 ≤ m ∧ m ≤ n ∧ primeCounting m + primeCounting n < primeCounting (m+n) :=
    Nat.find_spec hex
  let n := Nat.find hn
  obtain ⟨hm, hmn, bad⟩ := Nat.find_spec hn
  refine ⟨m, n, hm, hmn, bad, ?_, ?_⟩
  · intro t a ht htm hta
    by_contra! h
    exact Nat.find_min hex htm ⟨a,ht,hta,by rwa [add_comm t, add_comm (primeCounting t)]⟩
  · intro a ha han
    by_contra! h
    exact Nat.find_min hn han ⟨hm,ha,by rwa [add_comm m, add_comm (primeCounting m)]⟩

/-- Removing a positions on the left and b on the right leaves a shorter window. -/
private lemma delete_ends {m n : ℕ} (hmn : m ≤ n)
    (bad : primeCounting m + primeCounting n < primeCounting (m+n))
    (shorter : ∀ t a : ℕ, 135 ≤ t → t < m → t ≤ a →
      primeCounting (a+t) ≤ primeCounting a + primeCounting t)
    (a b : ℕ) (ht : 0 < a+b) (hb : a+b+135 ≤ m) :
    primeCounting m - primeCounting (m-(a+b)) <
      primeCounting (n+a) - primeCounting n +
      (primeCounting (n+m) - primeCounting (n+m-b)) := by
  have mid := shorter (m-(a+b)) (n+a) (by omega) (by omega) (by omega)
  rw [show n+a+(m-(a+b)) = n+m-b by omega] at mid
  rw [Nat.add_comm m n] at bad
  have le := Nat.monotone_primeCounting (Nat.sub_le m (a+b))
  omega

private lemma ends_prime {m n : ℕ} (hm : 135 < m) (hmn : m ≤ n)
    (bad : primeCounting m + primeCounting n < primeCounting (m+n))
    (shorter : ∀ t a : ℕ, 135 ≤ t → t < m → t ≤ a →
      primeCounting (a+t) ≤ primeCounting a + primeCounting t) :
    (n+1).Prime ∧ (n+m).Prime ∧ ¬m.Prime ∧ m % 2 = 1 ∧
    primeCounting (n+m) = primeCounting n + primeCounting m + 1 := by
  have left := shorter (m-1) (n+1) (by omega) (by omega) (by omega)
  have right := shorter (m-1) n (by omega) (by omega) (by omega)
  rw [show n+1+(m-1) = n+m by omega] at left
  rw [Nat.add_comm m n] at bad
  have stepA := pc_step n
  have stepB := pc_step (n+(m-1))
  rw [show n+(m-1)+1 = n+m by omega] at stepB
  have stepM := pc_step (m-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at stepM
  have hp : (n+1).Prime := by
    by_contra h
    rw [if_neg h] at stepA
    split at stepM <;> omega
  have hq : (n+m).Prime := by
    by_contra h
    rw [if_neg h] at stepB
    split at stepM <;> omega
  rw [if_pos hp] at stepA
  have hm' : ¬m.Prime := by
    intro h
    rw [if_pos h] at stepM
    omega
  rw [if_neg hm'] at stepM
  have p := hp.eq_two_or_odd
  have q := hq.eq_two_or_odd
  exact ⟨hp,hq,hm',by omega,by omega⟩

private lemma left_shift {m n : ℕ}
    (bad : primeCounting m + primeCounting n < primeCounting (m+n))
    (earlier : ∀ a : ℕ, m ≤ a → a < n →
      primeCounting (a+m) ≤ primeCounting a + primeCounting m)
    (h : ℕ) (hh : 0 < h) (hb : m+h ≤ n) :
    primeCounting n - primeCounting (n-h) <
      primeCounting (n+m) - primeCounting (n+m-h) := by
  have prev := earlier (n-h) (by omega) (by omega)
  rw [show n-h+m = n+m-h by omega] at prev
  rw [Nat.add_comm m n] at bad
  have le := Nat.monotone_primeCounting (Nat.sub_le n h)
  omega

private lemma window_bound {m a r d : ℕ} (hd : d ∣ m.factorial)
    (ha : m ≤ a) (hr : a % d = r % d) (h : ℕ) :
    primeCounting (a+h) - primeCounting a ≤
      Nat.count (fun i => d.Coprime (r+1+i)) h := by
  change Nat.count Nat.Prime (a+h+1) - Nat.count Nat.Prime (a+1) ≤ _
  rw [Nat.add_right_comm a h 1, Nat.count_add, Nat.add_sub_cancel_left]
  apply Nat.count_mono_left
  intro i _ hp
  have hnd : ¬ (a+1+i) ∣ d := fun e =>
    (show ¬ a+1+i ≤ m by omega) (hp.dvd_factorial.mp (dvd_trans e hd))
  have hh := hp.coprime_iff_not_dvd.mpr hnd
  have heq : (r+1+i) % d = (a+1+i) % d := by
    rw [Nat.add_mod (r+1), Nat.add_mod (a+1), Nat.add_mod r, Nat.add_mod a, hr]
  rw [Nat.Coprime, Nat.gcd_rec, heq, ← Nat.gcd_rec]
  exact hh.symm

/-- Any divisor of m! sieves every prime in both removed segments. -/
private lemma sieve_ends {m n d : ℕ} (hmn : m ≤ n) (hd : d ∣ m.factorial)
    (bad : primeCounting m + primeCounting n < primeCounting (m+n))
    (shorter : ∀ t a : ℕ, 135 ≤ t → t < m → t ≤ a →
      primeCounting (a+t) ≤ primeCounting a + primeCounting t)
    (a b : ℕ) (ht : 0 < a+b) (hb : a+b+135 ≤ m) :
    primeCounting m - primeCounting (m-(a+b)) <
      Nat.count (fun i => d.Coprime (n%d+1+i)) a +
      Nat.count (fun i => d.Coprime ((n%d+(m-b))%d+1+i)) b := by
  apply lt_of_lt_of_le (delete_ends hmn bad shorter a b ht hb)
  apply Nat.add_le_add
  · exact window_bound hd hmn (Nat.mod_mod _ _).symm a
  · have hu : n+m-b = n+(m-b) := by omega
    have he : (n+m-b)%d = ((n%d+(m-b))%d)%d := by
      rw [hu, Nat.mod_mod, Nat.mod_add_mod]
    have this := window_bound hd (show m ≤ n+m-b by omega) he b
    rwa [Nat.sub_add_cancel (show b ≤ n+m by omega)] at this

/-- At this residue the two eleven-position ends cannot both have four survivors. -/
private lemma obstruction_21 {m n : ℕ} (hm : 146 ≤ m) (hmn : m ≤ n)
    (bad : primeCounting m + primeCounting n < primeCounting (m+n))
    (shorter : ∀ t a : ℕ, 135 ≤ t → t < m → t ≤ a →
      primeCounting (a+t) ≤ primeCounting a + primeCounting t)
    (hr : m % 30 = 21) :
    primeCounting m - primeCounting (m-11) ≤ 2 := by
  have hd : 30 ∣ m.factorial := Nat.dvd_factorial (by decide) (by omega)
  have left := sieve_ends hmn hd bad shorter 11 0 (by decide) (by omega)
  have right := sieve_ends hmn hd bad shorter 0 11 (by decide) (by omega)
  have hmod : (n%30+(m-11))%30 = (n%30+10)%30 := by omega
  rw [hmod] at right
  simp only [count_zero, add_zero, zero_add] at left right
  have pairs : ∀ r : Fin 30,
      Nat.count (fun i => Coprime 30 (r.val+1+i)) 11 ≤ 3 ∨
      Nat.count (fun i => Coprime 30 ((r.val+10)%30+1+i)) 11 ≤ 3 := by
    decide +kernel
  rcases pairs ⟨n%30, Nat.mod_lt n (by decide)⟩ with h|h
  · exact Nat.le_of_lt_succ (lt_of_lt_of_le left h)
  · exact Nat.le_of_lt_succ (lt_of_lt_of_le right h)

/-- The least-prime-factor test counts the composite survivors exactly. -/
private lemma wheel_balance (a m : ℕ) (ha : 30 ≤ a) :
    Nat.count (fun i => Coprime 30 (a+1+i)) m + primeCounting a =
    primeCounting (a+m) +
      Nat.count (fun i => Coprime 30 (a+1+i) ∧ (a+1+i).minFac ^ 2 ≤ a+1+i) m := by
  induction m with
  | zero => simp
  | succ t ih =>
    rw [Nat.count_succ, Nat.count_succ, ← Nat.add_assoc a t 1, pc_step,
      Nat.add_right_comm a t 1]
    by_cases hp : (a+1+t).Prime
    · have hc := (hp.coprime_iff_not_dvd.mpr (show ¬ a+1+t ∣ 30 from
        fun hd => (show ¬ a+1+t ≤ 30 by omega) (Nat.le_of_dvd (by decide) hd))).symm
      have hx : ¬(a+1+t).minFac ^ 2 ≤ a+1+t := by
        rw [hp.minFac_eq]
        nlinarith
      rw [if_pos hc, if_pos hp, if_neg (fun h => hx h.2)]
      omega
    · have hx := Nat.minFac_sq_le_self (by omega : 0 < a+1+t) hp
      simp only [hp, ↓reduceIte, hx, and_true]
      omega

private lemma wheel_shift (a h : ℕ) :
    Nat.count (fun i => Coprime 30 (a+1+i)) h =
    Nat.count (fun i => Coprime 30 (a%30+1+i)) h := by
  have e : (fun i => Coprime 30 (a+1+i)) = (fun i => Coprime 30 (a%30+1+i)) := by
    funext i
    rw [Coprime, Coprime, Nat.gcd_rec 30 (a+1+i), Nat.gcd_rec 30 (a%30+1+i),
      Nat.add_assoc a, Nat.add_assoc (a%30), Nat.mod_add_mod]
  exact Nat.le_antisymm (Nat.count_mono_left fun i _ hi => (congrFun e i).mp hi)
    (Nat.count_mono_left fun i _ hi => (congrFun e i).mpr hi)

private lemma wheel_period (a m : ℕ) :
    Nat.count (fun i => Coprime 30 (a+1+i)) m =
      8 * (m / 30) + Nat.count (fun i => Coprime 30 (a%30+1+i)) (m%30) := by
  have block (u : ℕ) : Nat.count (fun i => Coprime 30 (u+1+i)) 30 = 8 := by
    rw [wheel_shift]
    have e : ∀ r : Fin 30, Nat.count (fun i => Coprime 30 (r.val+1+i)) 30 = 8 := by
      decide +kernel
    exact e ⟨u%30, Nat.mod_lt u (by decide)⟩
  have step (t : ℕ) : Nat.count (fun i => Coprime 30 (a+1+i)) (t+30) =
      Nat.count (fun i => Coprime 30 (a+1+i)) t + 8 := by
    rw [Nat.count_add]
    simp only [← Nat.add_assoc, Nat.add_right_comm a 1 t, block]
  have it (q r : ℕ) : Nat.count (fun i => Coprime 30 (a+1+i)) (r+30*q) =
      8*q + Nat.count (fun i => Coprime 30 (a%30+1+i)) r := by
    induction q with
    | zero => simpa using wheel_shift a r
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, step, ih]
      omega
  simpa only [Nat.mod_add_div] using it (m/30) (m%30)

set_option maxHeartbeats 2000000 in
/-- Full blocks contribute eight each. Prime endpoints restrict the remaining block. -/
private lemma band {m n : ℕ} (hm : 0 < m) (hn : 30 ≤ n) (hp : (n+1).Prime) (hq : (n+m).Prime) :
    ∃ b : ℕ, b ≤ 1 ∧ (8*m+18)/30+b = Nat.count (fun i => Coprime 30 (n+1+i)) m := by
  have h (z : ℕ) (hl : 30 < z) (hz : z.Prime) : Coprime 30 (z % 30) := by
    have hh := (hz.coprime_iff_not_dvd.mpr (show ¬ z ∣ 30 from
      fun e => (show ¬ z ≤ 30 by omega) (Nat.le_of_dvd (by decide) e))).symm
    rw [Coprime, Nat.gcd_rec, Nat.mod_mod, ← Nat.gcd_rec]
    exact hh
  have table : ∀ r t : Fin 30, Coprime 30 ((r.val+1)%30) → Coprime 30 ((r.val+t.val)%30) →
      (8*t.val+18)/30 ≤ Nat.count (fun i => Coprime 30 (r.val+1+i)) t.val ∧
      Nat.count (fun i => Coprime 30 (r.val+1+i)) t.val ≤ (8*t.val+18)/30+1 := by
    decide +kernel
  have l := h _ (by omega) hp
  have u := h _ (by omega) hq
  rw [Nat.add_mod n 1] at l
  rw [Nat.add_mod n m] at u
  have ht := table ⟨n%30, by omega⟩ ⟨m%30, by omega⟩ l u
  dsimp only at ht
  rw [wheel_period]
  refine ⟨8*(m/30) + Nat.count (fun i => Coprime 30 (n%30+1+i)) (m%30) - (8*m+18)/30, ?_, ?_⟩ <;> omega

/-- The first component counts survivors at the current start. The second
records whether all windows so far have met the proposed cap. -/
private lemma wheel_sound (w k : ℕ) (r : ℕ) (hr : r < 2310) :
  let c := Coprime 2310
  let _ : DecidablePred c := inferInstanceAs (DecidablePred (Coprime 2310))
  let f (a : ℕ) := Nat.count (fun i => c (a+1+i)) w
  let step (a v : ℕ) :=
    v + (if c (a+1+w) then 1 else 0) - (if c (a+1) then 1 else 0)
  let sweep : ℕ → ℕ × Bool := Nat.rec (f 0, decide (f 0 ≤ k))
    (fun a prev => (step a prev.1, prev.2 && decide (step a prev.1 ≤ k)))
  (sweep 2309).2 = true → Nat.count (fun i => Coprime 2310 (r+1+i)) w ≤ k := by
  intro c inst f step sweep
  have hs (a : ℕ) : f (a+1) = step a (f a) := by
    have e := Nat.count_add c (a+1) w
    have e' := Nat.count_add c (a+1+1) w
    rw [Nat.add_right_comm (a+1) 1 w, Nat.count_succ c (a+1+w),
      Nat.count_succ c (a+1), e] at e'
    dsimp only [step, f]
    omega
  have spec (u : ℕ) : (sweep u).1 = f u ∧
      ((sweep u).2 = true → ∀ i ≤ u, f i ≤ k) := by
    induction u with
    | zero =>
      refine ⟨rfl, ?_⟩
      intro h i hi
      obtain rfl : i = 0 := by omega
      exact of_decide_eq_true h
    | succ u ih =>
      change step u (sweep u).1 = f (u+1) ∧
        (((sweep u).2 && decide (step u (sweep u).1 ≤ k)) = true → ∀ i ≤ u+1, f i ≤ k)
      rw [ih.1, ← hs, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨rfl, ?_⟩
      rintro ⟨h,h'⟩ i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | he
      · exact h'
      exact ih.2 h i (by omega)
  exact fun h => (spec 2309).2 h r (by omega)

private lemma apply_cap {m n w k : ℕ} (hm : 135 ≤ m) (hn : m ≤ n) (hw : m ≤ w)
    (hk : k ≤ primeCounting m)
    (htab : ∀ r : ℕ, r < 2310 → Nat.count (fun i => Coprime 2310 (r+1+i)) w ≤ k) :
    primeCounting (m+n) ≤ primeCounting m + primeCounting n := by
  have hd : 2310 ∣ m.factorial := by
    have h : 2310 ∣ (11 : ℕ).factorial := by decide
    exact dvd_trans h (Nat.factorial_dvd_factorial (by omega))
  have h := window_bound hd hn (Nat.mod_mod n 2310).symm w
  have bound := h.trans (htab _ (Nat.mod_lt _ (by decide)))
  have smaller := Nat.monotone_primeCounting (Nat.add_le_add_left hw n)
  rw [Nat.add_comm m n]
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private lemma small_windows (m n : ℕ) (hm : 135 ≤ m) (hu : m ≤ 186) (hn : m ≤ n) :
    primeCounting (m+n) ≤ primeCounting m + primeCounting n := by
  by_cases hw144 : m ≤ 144
  · apply apply_cap (k := 32) hm hn hw144
    · exact le_trans (show 32 ≤ primeCounting 135 by decide +kernel)
       (Nat.monotone_primeCounting (by omega))
    · intro r hr
      apply wheel_sound _ _ r hr
      decide +kernel
  by_cases hw152 : m ≤ 152
  · apply apply_cap (k := 34) hm hn hw152
    · exact le_trans (show 34 ≤ primeCounting 145 by decide +kernel)
       (Nat.monotone_primeCounting (by omega))
    · intro r hr
      apply wheel_sound _ _ r hr
      decide +kernel
  by_cases hw160 : m ≤ 160
  · apply apply_cap (k := 36) hm hn hw160
    · exact le_trans (show 36 ≤ primeCounting 153 by decide +kernel)
       (Nat.monotone_primeCounting (by omega))
    · intro r hr
      apply wheel_sound _ _ r hr
      decide +kernel
  by_cases hw166 : m ≤ 166
  · apply apply_cap (k := 37) hm hn hw166
    · exact le_trans (show 37 ≤ primeCounting 161 by decide +kernel)
       (Nat.monotone_primeCounting (by omega))
    · intro r hr
      apply wheel_sound _ _ r hr
      decide +kernel
  by_cases hw174 : m ≤ 174
  · apply apply_cap (k := 39) hm hn hw174
    · exact le_trans (show 39 ≤ primeCounting 167 by decide +kernel)
       (Nat.monotone_primeCounting (by omega))
    · intro r hr
      apply wheel_sound _ _ r hr
      decide +kernel
  by_cases hw180 : m ≤ 180
  · apply apply_cap (k := 40) hm hn hw180
    · exact le_trans (show 40 ≤ primeCounting 175 by decide +kernel)
       (Nat.monotone_primeCounting (by omega))
    · intro r hr
      apply wheel_sound _ _ r hr
      decide +kernel
  apply apply_cap (k := 42) hm hn hu
  · exact le_trans (show 42 ≤ primeCounting 181 by decide +kernel)
       (Nat.monotone_primeCounting (by omega))
  · intro r hr
    apply wheel_sound _ _ r hr
    decide +kernel

/-- At the threshold of a first failure, deleting one point bounds every competitor
by the same prime population. The earliest tie is forced by minimality in n. -/
private lemma optimal_of_bad {m n k : ℕ} (hm : 135 < m) (hmn : m ≤ n)
    (hk : k = Nat.count (fun i => Coprime 30 (n+1+i)) m)
    (exactly : primeCounting (n+m) = primeCounting n + primeCounting m + 1)
    (shorter : ∀ t a : ℕ, 135 ≤ t → t < m → t ≤ a →
      primeCounting (a+t) ≤ primeCounting a + primeCounting t)
    (earlier : ∀ a : ℕ, m ≤ a → a < n →
      primeCounting (a+m) ≤ primeCounting a + primeCounting m) :
    let R (x : ℕ) := Nat.count (fun i => Coprime 30 (x+1+i)) m
    let C (x : ℕ) := Nat.count (fun i =>
      Coprime 30 (x+1+i) ∧ (x+1+i).minFac ^ 2 ≤ x+1+i) m
    let best (x : ℕ) := m ≤ x ∧ k ≤ R x ∧
      ∀ a, m ≤ a → k ≤ R a → C x ≤ C a ∧ (C a = C x → x ≤ a)
    (∀ x, best x ↔ x = n) ∧ C n < k - primeCounting m := by
  intro R C best
  have eqn (x : ℕ) (hx : m ≤ x) :
      R x + primeCounting x = primeCounting (x+m) + C x :=
    wheel_balance x m (by omega)
  have kr : R n = k := hk.symm
  have hn := eqn n hmn
  have opt : best n := by
    refine ⟨hmn, kr.ge, ?_⟩
    intro a ha hR
    have bal := eqn a ha
    have top : primeCounting (a+m) ≤ primeCounting a + primeCounting m + 1 := by
      have trim := shorter (m-1) a (by omega) (by omega) (by omega)
      have mono := Nat.monotone_primeCounting (Nat.sub_le m 1)
      have step := pc_step (a+(m-1))
      rw [show a+(m-1)+1 = a+m by omega] at step
      split at step <;> omega
    refine ⟨by omega, ?_⟩
    intro cost
    by_contra! e
    have := earlier a ha e
    omega
  refine ⟨?_, by omega⟩
  intro x
  constructor
  · intro h
    obtain ⟨a, b⟩ := h.2.2 n hmn kr.ge
    obtain ⟨c, d⟩ := opt.2.2 x h.1 h.2.1
    exact Nat.le_antisymm (b (by omega)) (d (by omega))
  · rintro rfl
    exact opt

private lemma near {m n : ℕ} (h : H2) (hm : 1731 < m) (hn : m ≤ n)
    (hd : n ≤ m + m / Nat.log 2 m) :
    primeCounting (m+n) ≤ primeCounting m + primeCounting n := by
  have h1 := Nat.monotone_primeCounting
    (show m+n ≤ 2*m + m / Nat.log 2 m by omega)
  have h2 := h m hm
  have h3 := Nat.monotone_primeCounting hn
  omega

private lemma count_strict (m : ℕ) (hm : 1 ≤ m) : primeCounting m < m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      decide
    have prev := ih (by omega)
    rw [pc_step]
    split <;> omega

/-- Extend to two below the next prime without changing the prime count. -/
private lemma next_width {m : ℕ} (hm : 187 ≤ m) (hu : m ≤ 1731) (ho : m % 2 = 1) :
    ∃ w : ℕ, m ≤ w ∧ w ≤ 1731 ∧ (w+2).Prime ∧ primeCounting w = primeCounting m := by
  have ex : ∃ w : ℕ, m ≤ w ∧ (w+2).Prime := ⟨1731, hu, by decide +kernel⟩
  let w := Nat.find ex
  have spec : m ≤ w ∧ (w+2).Prime := Nat.find_spec ex
  have cap : w ≤ 1731 := Nat.find_min' ex ⟨hu, by decide +kernel⟩
  have keep (j : ℕ) (hj : m+j ≤ w) : primeCounting (m+j) = primeCounting m := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← Nat.add_assoc, pc_step, ih (by omega)]
      have hn : ¬(m+j+1).Prime := by
        intro hp
        have hodd := hp.eq_two_or_odd
        have hpos : 0 < j := by omega
        exact Nat.find_min ex (show m+j-1 < w by omega)
          ⟨by omega, by rwa [show m+j-1+2 = m+j+1 by omega]⟩
      rw [if_neg hn, Nat.add_zero]
  refine ⟨w, spec.1, cap, spec.2, ?_⟩
  simpa only [Nat.add_sub_of_le spec.1] using keep (w-m) (by omega)

private lemma middle {m n : ℕ} (h : H1) (hm : 187 ≤ m) (hu : m ≤ 1731)
    (hn : m ≤ n) (ho : m % 2 = 1) (hp : (n+1).Prime) :
    primeCounting (m+n) ≤ primeCounting m + primeCounting n := by
  obtain ⟨w, hmw, hw, hw', eq⟩ := next_width hm hu ho
  let d := (primeCounting w + 1).factorial
  have hd : d ∣ m.factorial := by
    have lt := count_strict m (by omega)
    exact Nat.factorial_dvd_factorial (by omega)
  have hc : Coprime d (n%d+1) := by
    have hdv : ¬ n+1 ∣ d := fun e =>
      (show ¬ n+1 ≤ m by omega) (hp.dvd_factorial.mp (dvd_trans e hd))
    rw [Coprime, Nat.gcd_rec, Nat.mod_add_mod, ← Nat.gcd_rec]
    exact (hp.coprime_iff_not_dvd.mpr hdv).symm
  have hb := window_bound hd hn (Nat.mod_mod n d).symm w
  have cap := h w (by omega) hw hw' (n%d) (Nat.mod_lt n (Nat.factorial_pos _)) hc
  have le := Nat.monotone_primeCounting (Nat.add_le_add_left hmw n)
  rw [Nat.add_comm m n]
  have bound := hb.trans cap
  omega

theorem main : H1 → H2 → H3 → OMA.R_mo_30590_R1_H2_R1.H2 := by
  intro h1 h2 h3
  by_contra h
  have hex : ∃ m n : ℕ, 135 ≤ m ∧ m ≤ n ∧ primeCounting m + primeCounting n < primeCounting (m+n) := by
    by_contra! no
    exact h fun m n hm hn => no m n hm hn
  obtain ⟨m, n, hm, hmn, bad, shorter, earlier⟩ := minimal_window hex
  have h187 : 187 ≤ m := by
    by_contra! lt
    exact bad.not_ge (small_windows m n hm (by omega) hmn)
  obtain ⟨hp, hq, hc, ho, he⟩ := ends_prime (by omega) hmn bad shorter
  have large : 1731 < m := by
    by_contra! le
    exact bad.not_ge (middle h1 h187 le hmn ho hp)
  have far : m + m / Nat.log 2 m < n := by
    by_contra! le
    exact bad.not_ge (near h2 large hmn le)
  obtain ⟨b, hb, hk⟩ := band (by omega) (by omega) hp hq
  obtain ⟨unique, miss⟩ := optimal_of_bad (by omega) hmn hk he shorter earlier
  exact miss.not_ge (h3 m b large ho hc hb (obstruction_21 (by omega) hmn bad shorter)
    n unique far hk.symm hp hq (delete_ends hmn bad shorter) (left_shift bad earlier))

end OMA.R_mo_30590_R1_H2_R1_H2_R1
