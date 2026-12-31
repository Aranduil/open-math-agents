import OMAReductions.R_good_permutations_composite_mersenne_R1_H3_R1_H1_R1

-- Reduction good-permutations-composite-mersenne.R1.H3.R1.H1.R1.H2.R1 of step good-permutations-composite-mersenne.R1.H3.R1.H1.R1.H2

/-
Write q = 2^(m-1) and p = q/2. A mark is a nonzero projected
triple sum modulo three. Only their support and the interior
no-integral-mean hypothesis are needed for the length bound.

* length_fifteen rules out all runs of seven through fourteen
  consecutive marks when these are the only marks. It treats
  intervals on one side and those meeting the center separately.
* affine_period and short_period give a global dyadic translation
  from an affine residue strip with bounded complement.
* profile_side and profile_middle apply this to the two shorter
  geometries. Reversing and complementing preserve the hypotheses.

H1, H2 and H3 are the remaining side, short central and long central
cases. In H1 and H2 the period is imposed only on a projection.
-/

namespace OMA.R_good_permutations_composite_mersenne_R1_H3_R1_H1_R1_H2_R1
open Finset
open OMA.R_good_permutations_composite_mersenne_R1_H3_R1
open OMA.R_good_permutations_composite_mersenne_R1_H3_R1_H1_R1
open InteriorPairs

/-- Compare a pair at distance d inside a permutation of size 4d.
Only the last of the four entries may lack the right-hand congruence. -/
theorem clamp_four {d x a b c e u v : ℕ} (_nz : ¬ 3 ∣ d)
    (ax : a % 3 = x % 3) (ac : c % 3 = (x+2*d) % 3)
    (ae : e % 3 ≠ (x+3*d+4*d) % 3)
    (first : a+c = 2*u+2*d)
    (second : (b=v ∧ e=v+2*d) ∨ (b=v+2*d ∧ e=v))
    (lower : u=v+d ∨ v=u+d) : b % 3 = (x+d) % 3 := by
  rcases lower with h|h <;> rcases second with h'|h' <;> omega

/-- If the tail after 2d+1 has the identity residue modulo 3, a site
with that residue at x forces the same at x+d.  At the last column we
need one extra level or a one-sided constraint on the omitted endpoint. -/
theorem descend_colour {m j : ℕ} (hj : 2 ≤ j) (hm : j+2 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {d x : ℕ} (ed : d = 2^j) (lo : 2 ≤ x) (hi : x < d)
    (right : ∀ i, 2*d+2 ≤ i → i ≤ 2^m-2 → b i % 3 = i % 3)
    (edge : x+1 < d ∨ j+3 ≤ m ∨ b (2^m-1) % 3 ≠ (2^m-1+2^m) % 3)
    (hx : b x % 3 = x % 3) : b (x+d) % 3 = (x+d) % 3 := by
  have hd : 4 ≤ d := ed ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have nz : ¬ 3 ∣ d := by
    rw [ed]
    exact fun bad => (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
  induction m using Nat.strong_induction_on generalizing b with
  | h m ih =>
    let p := 2^(m-1)
    have hn : 2^m = 2*p := pow_succ_pred (by omega)
    have hl := isIso_bar (by omega : 2 ≤ m) hb
    rcases hm.eq_or_lt with em|gt
    · have ep : 2*d = 2^(m-1) := by
        rw [show m-1=j+1 by omega, pow_succ, ed, Nat.mul_comm]
      have eq : d = 2^(m-1-1) := by rw [show m-1-1=j by omega, ed]
      change 2*d=p at ep
      have hh := paired_image_sum (by omega) hb (p:=2*d) ep (t:=x) (by omega) (by omega)
      have hh' := pair_values (by omega) hb (p:=2*d) ep (i:=x+d) (by omega) (by omega)
      have cross := paired_choices (by omega) hl eq (i:=x) (by omega) hi
      change b x % p = b (x+d) % p + d ∨ b (x+d) % p = b x % p + d at cross
      rw [← ep] at cross
      refine clamp_four nz hx (right (x+2*d) (by omega) (by omega)) ?_ hh hh' cross
      by_cases last : x+d+2*d = 2^m-1
      · rw [last]
        exact (edge.resolve_left (by omega) |>.resolve_left (by omega)) ∘
          fun h => h.trans (by congr 1; omega)
      · have ok := right (x+d+2*d) (by omega) (by omega)
        omega
    have large : 4*d ≤ p := by
      have g := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+2 ≤ m-1 by omega)
      rw [show j+2=j+1+1 by omega, pow_succ, pow_succ, ← ed] at g
      omega
    suffices good : b (x+d) % p % 3 = (x+d) % 3 by
      have aa := right (x+d+p) (by omega) (by omega)
      have cc := paired_image_sum (by omega) hb (p:=p) rfl (t:=x+d) (by omega) (by omega)
      omega
    refine ih (m-1) (by omega) (by omega) hl ?_ ?_ ?_
    · intro i l u
      change i ≤ p-2 at u
      change b i % p % 3 = i % 3
      have aa := right i l (by omega)
      have bb := right (i+p) (by omega) (by omega)
      have cc := paired_image_sum (by omega) hb (p:=p) rfl (t:=i) (by omega) (by omega)
      omega
    · right
      right
      change b (p-1) % p % 3 ≠ (p-1+p) % 3
      have z : ¬ 3 ∣ p := fun bad =>
        (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
      have aa := right (p-1) (by omega) (by omega)
      rcases pair_values (by omega) hb (p:=p) rfl (i:=p-1) (by omega) (by omega) with h|h <;> omega
    · change b x % p % 3 = x % 3
      have aa := right (x+p) (by omega) (by omega)
      have cc := paired_image_sum (by omega) hb (p:=p) rfl (t:=x) (by omega) (by omega)
      omega

/-- The identity residue on the tail starting at 5d prevents a
positive colour at d. At order 4d the image at d can only be d or 3d. -/
theorem fifth_anchor {m j : ℕ} (hj : 2 ≤ j) (hm : j+2 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {d : ℕ} (ed : d = 2^j)
    (right : ∀ i, 5*d ≤ i → i ≤ 2^m-2 → b i % 3 = i % 3) :
    b d % 3 ≠ (d+2^m) % 3 := by
  have hd : 4 ≤ d := ed ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have nz : ¬ 3 ∣ d := by
    rw [ed]
    exact fun bad => (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
  induction m using Nat.strong_induction_on generalizing b with
  | h m ih =>
    let p := 2^(m-1)
    have hn : 2^m = 2*p := pow_succ_pred (by omega)
    have hl := isIso_bar (by omega : 2 ≤ m) hb
    rcases hm.eq_or_lt with em|gt
    · have ep : 2*d = 2^(m-1) := by
        rw [show m-1=j+1 by omega, pow_succ, ed, Nat.mul_comm]
      have eq : d = 2^(m-1-1) := by rw [show m-1-1=j by omega, ed]
      have half : b d % p = d := by
        rw [eq]
        exact a_half (by omega) hl
      change 2*d=p at ep
      rcases pair_values (by omega) hb (p:=p) rfl (i:=d) (by omega) (by omega) with h|h <;> omega
    have large : 4*d ≤ p := by
      have g := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+2 ≤ m-1 by omega)
      rw [show j+2=j+1+1 by omega, pow_succ, pow_succ, ← ed] at g
      omega
    intro bad
    refine ih (m-1) (by omega) (by omega) hl ?_ ?_
    · intro i l u
      change i ≤ p-2 at u
      change b i % p % 3 = i % 3
      have aa := right i l (by omega)
      have bb := right (i+p) (by omega) (by omega)
      have cc := paired_image_sum (by omega) hb (p:=p) rfl (t:=i) (by omega) (by omega)
      omega
    · change b d % p % 3 = (d+p) % 3
      have aa := right (d+p) (by omega) (by omega)
      have cc := paired_image_sum (by omega) hb (p:=p) rfl (t:=d) (by omega) (by omega)
      omega

/-- If the left and right flanks have identity colour there must be
a clean triple inside the claimed interval. Select the largest dyadic d
at most u−2. Compare the first three sites with their translates by d. -/
theorem matching_flanks {m : ℕ} (hm : 5 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {l u : ℕ} (sl : 3 ≤ l) (width : l+6 ≤ u) (su : u < 2^(m-1))
    (left : ∀ i, 2 ≤ i → i ≤ l+1 → b i % 3 = i % 3)
    (right : ∀ i, u < i → i ≤ 2^m-2 → b i % 3 = i % 3)
    (run : ∀ i, l ≤ i → i ≤ u → ¬ 3 ∣ b i + b (i+1) + b (i+2)) : False := by
  obtain ⟨j,hj,dl,du⟩ := power_before (u:=u-2) (by omega)
  let d := 2^j
  have hd : 4 ≤ d := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hn : 2^m = 2*2^(m-1) := pow_succ_pred (by omega)
  have jm : j+2 ≤ m := by
    by_contra bad
    have t := Nat.pow_le_pow_right (by decide : 0 < 2) (show m-1 ≤ j by omega)
    omega
  have forced (i : ℕ) (lo : 2 ≤ i) (hi : i < d) (il : i ≤ l+1)
      (edge : i+1 < d ∨ d=4) : b (i+d) % 3 = (i+d) % 3 := by
    refine descend_colour hj jm hb rfl lo hi (fun t a c => right t (by omega) c) ?_ (left i lo il)
    rcases edge with h|h
    · exact Or.inl h
    · have jj : j ≤ 2 := by
        by_contra bad
        have t := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ j by omega)
        omega
      exact Or.inr (Or.inl (by omega))
  by_cases next : l ≤ 2+d
  · have a := forced 2 le_rfl (by omega) (by omega) (by omega)
    have b3 := forced 3 (by omega) (by omega) (by omega) (by omega)
    have gap : d=4 ∨ 8 ≤ d := by
      rcases hj.eq_or_lt with h|h
      · left
        rw [show d=2^j from rfl, ← h]
        rfl
      · exact Or.inr (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ j))
    have b4 : b (4+d) % 3 = (4+d) % 3 := by
      rcases gap with h|h
      · rw [h]
        change b 8 % 3 = 8 % 3
        refine power_pin (j:=3) hb (by decide) (by omega) (by decide)
          (by have : 32 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega) (by decide) ?_
        intro i il iu fact ni
        change 8 ∣ i at fact
        have even : 2 ∣ 2^m := pow_dvd_pow 2 (show 1 ≤ m by omega)
        exact right i (by omega) (by omega)
      · exact forced 4 (by omega) (by omega) (by omega) (by omega)
    apply run (2+d) next (by omega)
    rw [show 2+d+1=3+d by omega, show 2+d+2=4+d by omega]
    omega
  · have h := forced (l+2-d) (by omega) (by omega) (by omega) (by omega)
    rw [show l+2-d+d=l+2 by omega] at h
    have a := left l (by omega) (by omega)
    have z := left (l+1) (by omega) le_rfl
    exact run l le_rfl (by omega) (by omega)

/-- In a one-sided run starting away from the endpoint, the left
flank has the opposite offset and the interval is necessarily wide. -/
theorem side_profile {m : ℕ} (hm : 5 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {l u : ℕ} (sl : 3 ≤ l) (width : l+6 ≤ u) (su : u < 2^(m-1))
    (left : ∀ i, 2 ≤ i → i < l → 3 ∣ b i + b (i+1) + b (i+2))
    (right : ∀ i, u < i → i ≤ 2^m-2 → b i % 3 = i % 3)
    (run : ∀ i, l ≤ i → i ≤ u → ¬ 3 ∣ b i + b (i+1) + b (i+2)) :
    (∀ i, 2 ≤ i → i ≤ l+1 → b i % 3 = (i+2^m)%3) ∧
      ∃ j : ℕ, 2 ≤ j ∧ 2^j ≤ l+1 ∧ l+1 < 2*2^j ∧ 5*2^j ≤ u := by
  let p := 2^(m-1)
  have hn : 2^m = 2*p := pow_succ_pred (by omega)
  have pair (j : ℕ) (l : 1 ≤ j) (u : j < p) :
      b j = b (j+p)+p ∨ b (j+p) = b j+p := paired_choices (by omega) hb rfl l u
  have x := right (2+p) (by omega) (by omega)
  have y := right (3+p) (by omega) (by omega)
  have z := right (4+p) (by omega) (by omega)
  have g : 3 ∣ b (2+p) + b (3+p) + b (4+p) := by omega
  have slope : (b 3 + 2*b 2) % 3 = (3 + 2*2 : ℕ) % 3 := by
    have v := translated_slope (left 2 le_rfl (by omega)) g
      (pair 2 (by omega) (by omega)) (pair 3 (by omega) (by omega))
      (pair 4 (by omega) (by omega))
    change (b 3 + 2*b 2) % 3 = (b (3+p) + 2*b (2+p)) % 3 at v
    omega
  have head : b 2 % 3 = (2+2^m)%3 := by
    rcases pair 2 (by omega) (by omega) with h|h
    · omega
    · exact (matching_flanks hm hb sl width su
        (match_clean_interval b (fun i => i) (d:=2) le_rfl (by omega) (r:=2) le_rfl
          (by omega) (fun i a c => left i a (by omega)) (fun i _ _ => triple_line i)
          (show b 2 % 3 = 2%3 by omega) slope)
        right run).elim
  have first : ∀ i, 2 ≤ i → i ≤ l+1 → b i % 3 = (i+2^m)%3 := by
    refine match_clean_interval b (fun i => i+2^m) (d:=2) le_rfl (by omega)
      (r:=2) le_rfl (by omega) (fun i a c => left i a (by omega)) ?_ head ?_
    · intro i _ _
      omega
    · change (b 3 + 2*b 2) % 3 = (3+2^m + 2*(2+2^m)) % 3
      omega
  obtain ⟨j,hj,dl,du⟩ := power_before (u:=l+1) (by omega)
  have jm : j+2 ≤ m := by
    by_contra bad
    have t := Nat.pow_le_pow_right (by decide : 0 < 2) (show m-1 ≤ j by omega)
    omega
  refine ⟨first, j, hj, dl, du, ?_⟩
  by_contra bad
  have d4 : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  exact fifth_anchor hj jm hb rfl (fun i a c => right i (by omega) c) (first (2^j) (by omega) dl)

/-- The seven successive sibling choices enumerate every rooted isometry
of order sixteen. A negative finite test gives an extensional certificate. -/
theorem inspect16 {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^4-1)) (Set.Icc 1 (2^4-1)) ∧
      ∀ j, 1 ≤ j → j < 4 → ∀ s t, 1 ≤ s → s ≤ 2^4-1 → 1 ≤ t → t ≤ 2^4-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    (test : (ℕ → ℕ) → Bool) :
    let pick (d x : ℕ) (f : ℕ → Bool) :=
      (List.range (8/d)).any fun k => f ((x+d)%(2*d)+2*d*k)
    let T (x₁ x₂ x₃ x₄ x₅ x₆ x₇ m : ℕ) (i : ℕ) :=
      [0,x₁,x₂,x₃,x₄,x₅,x₆,x₇,m,
        (x₁+8)%16,(x₂+8)%16,(x₃+8)%16,(x₄+8)%16,(x₅+8)%16,(x₆+8)%16,(x₇+8)%16].getD i 0
    let search (pick : ℕ → ℕ → (ℕ → Bool) → Bool) (m : ℕ) :=
      pick 1 m fun x₁ =>
      pick 2 m fun x₂ =>
      pick 2 x₁ fun x₃ =>
      pick 4 m fun x₄ =>
      pick 4 x₁ fun x₅ =>
      pick 4 x₂ fun x₆ =>
      pick 4 x₃ fun x₇ =>
      test (T x₁ x₂ x₃ x₄ x₅ x₆ x₇ m)
    search pick 8 = false →
    ∃ v, (∀ i, 1 ≤ i → i ≤ 15 → v i = b i) ∧ test v = false := by
  intro pick T search run
  have mid : b 8 = 8 := a_half (m:=4) (by decide) hb
  have take {i j d : ℕ} (hi : 1 ≤ i ∧ i < 8) (hj : 1 ≤ j ∧ j ≤ 8)
      (hd : d=1 ∨ d=2 ∨ d=4) (addr : i%(2*d)=(j+d)%(2*d))
      {f : ℕ → Bool} (rest : f (b i) = true) : pick d (b j) f = true := by
    obtain ⟨k,hk,eq⟩ := strict_digit hb hi hj hd addr
    exact List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk, by rw [eq]; exact rest⟩
  have paired (i : ℕ) (l : 1 ≤ i) (u : i < 8) : (b i+8)%16=b (i+8) := by
    have x : 1 ≤ b i ∧ b i ≤ 15 := bmem hb.1 l (by omega)
    have y : 1 ≤ b (i+8) ∧ b (i+8) ≤ 15 := bmem hb.1 (by omega) (by omega)
    have z := paired_choices (m:=4) (by decide) hb (r:=8) rfl l u
    omega
  let v := T (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8)
  have read (i : ℕ) (l : 1 ≤ i) (u : i ≤ 15) : v i = b i := by
    unfold v T
    simp only [paired 1 (by decide) (by decide), paired 2 (by decide) (by decide),
      paired 3 (by decide) (by decide), paired 4 (by decide) (by decide),
      paired 5 (by decide) (by decide), paired 6 (by decide) (by decide),
      paired 7 (by decide) (by decide)]
    interval_cases i <;> rfl
  refine ⟨v,read,?_⟩
  by_contra bad
  have path (P : ℕ → ℕ → (ℕ → Bool) → Bool)
      (take : ∀ {i j d : ℕ}, 1 ≤ i ∧ i < 8 → 1 ≤ j ∧ j ≤ 8 →
        (d=1 ∨ d=2 ∨ d=4) → i%(2*d)=(j+d)%(2*d) →
        ∀ {f : ℕ → Bool}, f (b i) = true → P d (b j) f = true) :
      search P (b 8) = true := by
    unfold search
    refine take (i:=1) (j:=8) (d:=1) (by decide) (by decide) (by decide) (by decide) ?_
    refine take (i:=2) (j:=8) (d:=2) (by decide) (by decide) (by decide) (by decide) ?_
    refine take (i:=3) (j:=1) (d:=2) (by decide) (by decide) (by decide) (by decide) ?_
    refine take (i:=4) (j:=8) (d:=4) (by decide) (by decide) (by decide) (by decide) ?_
    refine take (i:=5) (j:=1) (d:=4) (by decide) (by decide) (by decide) (by decide) ?_
    refine take (i:=6) (j:=2) (d:=4) (by decide) (by decide) (by decide) (by decide) ?_
    refine take (i:=7) (j:=3) (d:=4) (by decide) (by decide) (by decide) (by decide) ?_
    exact Bool.eq_true_of_not_eq_false bad
  have hit := path pick take
  rw [mid, run] at hit
  contradiction

/- At order sixteen, binary residue errors and the seven initial
marked triples force a shift of four on precisely two classes modulo four.
Each of the seven choices fixes a binary sibling in the other half. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 2500 in
theorem edge_sixteen {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^4-1)) (Set.Icc 1 (2^4-1)) ∧
      ∀ j, 1 ≤ j → j < 4 → ∀ s t, 1 ≤ s → s ≤ 2^4-1 → 1 ≤ t → t ≤ 2^4-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    (binary : ∀ i, 1 ≤ i → i ≤ 14 → b i % 3 = i % 3 ∨ b i % 3 = (i+16) % 3)
    (marks : ∀ i, 2 ≤ i → i ≤ 8 → ¬ 3 ∣ b i + b (i+1) + b (i+2)) :
    ∃ z : ℕ, 1 ≤ z ∧ z ≤ 3 ∧ ∀ t, 1 ≤ t → t ≤ 15 →
      b t = (t + 4*(if t%4=0 ∨ t%4=z then 0 else 1))%16 := by
  let test (v : ℕ → ℕ) :=
    ((List.range 14).all fun k =>
      let i := k+1
      v i % 3 == i % 3 || v i % 3 == (i+16) % 3) &&
    ((List.range 7).all fun k =>
      let i := k+2
      (v i + v (i+1) + v (i+2)) % 3 != 0) &&
    !((List.range 3).any fun j =>
       (List.range 15).all fun k =>
          let t := k+1
          v t == (t + 4*(if t%4=0 ∨ t%4=j+1 then 0 else 1))%16)
  obtain ⟨v,read,cert⟩ := inspect16 hb test (by decide +kernel)
  by_contra bad
  suffices test v = true by rw [cert] at this; contradiction
  unfold test
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩, ?_⟩
  · intro k hk
    have hi := List.mem_range.mp hk
    simp only [read (k+1) (by omega) (by omega), Bool.or_eq_true, beq_iff_eq]
    exact binary _ (by omega) (by omega)
  · intro k hk
    have hi := List.mem_range.mp hk
    simp only [read (k+2) (by omega) (by omega), read (k+2+1) (by omega) (by omega),
      read (k+2+2) (by omega) (by omega), bne_iff_ne]
    exact fun eq => marks (k+2) (by omega) (by omega) (Nat.dvd_iff_mod_eq_zero.mpr eq)
  · by_contra wrong
    obtain ⟨j,hj,all⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false wrong)
    have hj' := List.mem_range.mp hj
    refine bad ⟨j+1, by omega, by omega, ?_⟩
    intro t tl tu
    have ok := List.all_eq_true.mp all (t-1) (List.mem_range.mpr (by omega))
    simp only [Nat.sub_add_cancel tl, read t tl tu, beq_iff_eq] at ok
    exact ok

theorem lift_edge_pair {p i u x y w d : ℕ} (hp : 16 ≤ p) (hn : ¬ 3 ∣ p)
    (ui : u ≤ 11) (ip : i < p) (wh : w < p) (dh : d = 0 ∨ d = 12)
    (h : w+d = i ∨ w+d = i+p)
    (pair : (x=w ∧ y=w+p) ∨ (x=w+p ∧ y=w))
    (low : u < i → x % 3 = i % 3)
    (high : i ≤ p-2 → y % 3 = (i+p) % 3) :
    (x+d = i ∨ x+d = i+2*p) ∧ y+d = i+p := by
  rcases pair with g|g <;> rcases h with l|l <;> omega

/-- The order-sixteen test propagates up all levels. The endpoint
not tested on the upper row is controlled by the lower row instead. -/
theorem edge_shape {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {u : ℕ} (ul : 8 ≤ u) (uu : u ≤ 15)
    (binary : ∀ i, 1 ≤ i → i ≤ 14 → b i % 3 = i % 3 ∨ b i % 3 = (i+2^m) % 3)
    (marks : ∀ i, 2 ≤ i → i ≤ u → i+2 ≤ 2^m-2 → ¬ 3 ∣ b i + b (i+1) + b (i+2))
    (right : ∀ i, u < i → i ≤ 2^m-2 → b i % 3 = i % 3) :
    u ≤ 11 ∧ ∃ z : ℕ, 1 ≤ z ∧ z ≤ 3 ∧ ∀ t, 1 ≤ t → t ≤ 2^m-1 →
      let y := b t + (if t%4=0 ∨ t%4=z then 0 else 12)
      y = t ∨ y = t+2^m := by
  induction m using Nat.strong_induction_on generalizing b with
  | h m ih =>
    rcases hm.eq_or_lt with he|gt
    · subst m
      obtain ⟨z,zl,zu,hz⟩ := edge_sixteen hb binary (fun i l r => marks i l (by omega) (by omega))
      have clean (i : ℕ) (l : 12 ≤ i) (r : i ≤ 15) : b i % 3 = i % 3 := by
        have w := hz i (by omega) r
        split at w <;> omega
      refine ⟨?_,z,zl,zu,?_⟩
      · by_contra bad
        have a := clean 12 (by decide) (by decide)
        have c := clean 13 (by decide) (by decide)
        have d := clean 14 (by decide) (by decide)
        apply marks 12 (by decide) (by omega) (by decide)
        change 3 ∣ b 12 + b 13 + b 14
        omega
      · intro t l r
        have w := hz t l r
        dsimp only
        split at w <;> rename_i cond
        · simp only [if_pos cond]
          omega
        · simp only [if_neg cond]
          omega
    let p := 2^(m-1)
    have hn : 2^m = 2*p := pow_succ_pred (by omega)
    have hp : 16 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
    have np : ¬ 3 ∣ p := fun bad =>
      (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
    have hp4 : 4 ∣ p := pow_dvd_pow 2 (show 2 ≤ m-1 by omega)
    have high (t : ℕ) (l : 1 ≤ t) (r : t ≤ p-2) : b (t+p) % 3 = (t+p) % 3 :=
      right _ (by omega) (by omega)
    have flip (t : ℕ) (l : 1 ≤ t) (r : t ≤ p-2) : 3 ∣ b t + b t%p + t := by
      have a := high t l r
      have c := paired_image_sum (by omega) hb (p:=p) rfl (t:=t) l (by omega)
      omega
    have mid : u ≤ 11 ∧ ∃ z : ℕ, 1 ≤ z ∧ z ≤ 3 ∧ ∀ t, 1 ≤ t → t ≤ p-1 →
        let y := b t%p + (if t%4=0 ∨ t%4=z then 0 else 12)
        y = t ∨ y = t+p := by
      refine ih (m-1) (by omega) (by omega) (isIso_bar (by omega) hb) ?_ ?_ ?_
      · intro i l r
        change b i%p%3 = i%3 ∨ b i%p%3 = (i+p)%3
        have a := high i l (by omega)
        rcases pair_values (by omega) hb (p:=p) rfl (i:=i) l (by omega) with w|w <;> omega
      · intro i l r g
        change i+2 ≤ p-2 at g
        have a := flip i (by omega) (by omega)
        have c := flip (i+1) (by omega) (by omega)
        have d := flip (i+2) (by omega) g
        have e := marks i l r (by omega)
        omega
      · intro i l r
        change i ≤ p-2 at r
        have a := flip i (by omega) r
        have w := right i l (by omega)
        omega
    obtain ⟨small,z,zl,zu,hz⟩ := mid
    let D (i : ℕ) := if i%4=0 ∨ i%4=z then 0 else 12
    have step (i : ℕ) (l : 1 ≤ i) (r : i < p) :
        (b i+D i=i ∨ b i+D i=i+2*p) ∧ b (i+p)+D i=i+p := by
      refine lift_edge_pair hp np small r (Nat.mod_lt (b i) (by omega : 0 < p))
        (by unfold D; split <;> omega) (hz i l (by omega))
        (pair_values (by omega) hb (p:=p) rfl l r)
        (fun il => right i il (by omega)) (high i l)
    refine ⟨small,z,zl,zu,?_⟩
    intro t tl tu
    change b t+D t = t ∨ b t+D t = t+2^m
    rcases lt_trichotomy t p with lt|eq|gt
    · rw [hn]
      exact (step t tl lt).1
    · have fixed : b p = p := a_half (by omega) hb
      left
      rw [eq, fixed]
      unfold D
      simp only [if_pos (Or.inl (Nat.dvd_iff_mod_eq_zero.mp hp4) : p%4=0 ∨ p%4=z), add_zero]
    · left
      have hx := (step (t-p) (by omega) (by omega)).2
      have e : D (t-p) = D t := by unfold D; rw [show (t-p)%4=t%4 by omega]
      rw [e, Nat.sub_add_cancel (by omega : p ≤ t)] at hx
      exact hx

open InteriorDensity

/-- Doubling both corrections in a signed pair does not affect the
density obstruction. Add C before applying the original lemma. -/
theorem twice_signed {d B X C Y q : ℕ} (base : d ∣ B+2*C)
    (corr : d ∣ C+3 ∨ C ≡ 3 [MOD d]) (pair : Y+2*X = B+q*d)
    (first : ¬ d ∣ B+2*X) (second : ¬ d ∣ Y) :
    ¬ (d ∣ X+3 ∨ X ≡ 3 [MOD d]) := by
  have a : d ∣ B+C+C := by rwa [show B+C+C = B+2*C by omega]
  refine exclude_signed (Y:=Y+X+C) (X:=X) (q:=q) a corr (by omega) ?_ ?_
  · intro bad
    have h := dvd_mul_of_dvd_right bad 2
    rw [show 2*(B+C+X) = B+2*C+(B+2*X) by omega] at h
    exact first ((Nat.dvd_add_iff_right base).mpr h)
  · intro bad
    have h := dvd_mul_of_dvd_right bad 2
    rw [show 2*(Y+X+C) = (B+2*C+q*d)+Y by omega] at h
    exact second ((Nat.dvd_add_iff_right (dvd_add base (dvd_mul_left d q))).mpr h)

/-- Two marked classes in a period of four give the balanced count
on odd windows, whether the marked classes are adjacent or opposite. -/
theorem balanced_four (s : ℕ) {d z : ℕ} (odd : Odd d) (zl : 1 ≤ z) (zu : z ≤ 3) :
    let C := ∑ i ∈ range d, if (s+i)%4=0 ∨ (s+i)%4=z then 0 else 6
    d ∣ C+3 ∨ C ≡ 3 [MOD d] := by
  let f (i : ℕ) := if (s+i)%4=0 ∨ (s+i)%4=z then 0 else 6
  have four (i : ℕ) : f i + f (i+1) + f (i+2) + f (i+3) = 12 := by
    unfold f
    split_ifs <;> omega
  have bit (i : ℕ) : f i = 0 ∨ f i = 6 := by unfold f; split <;> omega
  have counts (k : ℕ) : (∑ i ∈ range (2*k+1), f i) = 6*k ∨
      (∑ i ∈ range (2*k+1), f i) = 6*k+6 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _|(_|n)
      · exact (by simpa using bit 0)
      · change (∑ i ∈ range 3, f i) = 6 ∨ (∑ i ∈ range 3, f i) = 12
        simp only [sum_range_succ, range_zero, sum_empty, zero_add]
        have H : f 0 + f 1 + f 2 + f 3 = 12 := four 0
        have g := bit 3
        omega
      · rw [show 2*n.succ.succ+1 = (2*n+1)+1+1+1+1 by omega,
          sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
        have g := ih n (by omega)
        have H : f (2*n+1) + f (2*n+2) + f (2*n+3) + f (2*n+4) = 12 :=
          four (2*n+1)
        omega
  obtain ⟨k, rfl⟩ := odd
  change (2*k+1) ∣ (∑ i ∈ range (2*k+1), f i)+3 ∨
    (∑ i ∈ range (2*k+1), f i) ≡ 3 [MOD 2*k+1]
  rcases counts k with h|h
  · exact Or.inl ⟨3, by omega⟩
  · right
    unfold Nat.ModEq
    rw [h, show 6*k+6 = 3+(2*k+1)*3 by omega, Nat.add_mul_mod_self_left]

/-- A regular strip with a common offset and displacement twelve
cannot occur. Shift the origin of the binary word by L. -/
theorem no_shift_twelve {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q p z L K : ℕ} (eq : q = 2^(m-1)) (ep : p = 2^(m-1-1))
    (zl : 1 ≤ z) (zu : z ≤ 3) (bound : L ≤ p)
    (strip : ∀ i, 6+L ≤ i → i ≤ p-2+L →
      a i%q + (if i%4=0 ∨ i%4=z then 0 else 12) = i + K) : False := by
  have hn : 2^m = 2*q := eq ▸ pow_succ_pred (m:=m) (by omega)
  have hp : q = 2*p := by rw [eq,ep]; exact pow_succ_pred (by omega)
  let r := 2^(m-1-1-1)
  have hr : p = 2*r := by rw [ep]; exact pow_succ_pred (by omega)
  have he : r%2 = 0 := by
    have : r = 2*2^(m-1-1-1-1) := pow_succ_pred (by omega)
    omega
  have large : 16 ≤ p := ep ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1-1)
  apply forbidden_density ep hr he large (fun i => a (L+i)/q)
  · intro i lo hi
    subst q
    exact (top_bit (by omega) ha (t:=L+i) (by omega) (by omega)).2.2.2
  intro s d sl su dl od
  let v := L+s
  let u := v+d-1
  have len : u+1-v = d := by unfold u; omega
  have side : 2 ≤ v ∧ v < u ∧ u ≤ q-2 := by unfold u v; omega
  let B := ∑ t ∈ Icc v u, a t % q
  let C := ∑ t ∈ Icc v u, if t%4=0 ∨ t%4=z then 0 else 6
  let X := ∑ t ∈ Icc v u, a t / q
  have base : d ∣ B+2*C := by
    have same : B+2*C = ∑ t ∈ Icc v u, (t+K) := by
      unfold B C
      rw [Finset.mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      obtain ⟨l,r⟩ := mem_Icc.mp ht
      have e := strip t (by unfold v at l; omega) (by unfold u v at r; omega)
      split at e <;> rename_i cond
      · rw [if_pos cond]
        exact e
      · rw [if_neg cond]
        exact e
    rw [same, sum_add_distrib, sum_const, Nat.card_Icc, len, smul_eq_mul]
    refine dvd_add ?_ (dvd_mul_right _ _)
    have odd := Nat.odd_iff.mp od
    have g := InteriorIdentity.identity_mean (j:=v-1) (u:=u) (by omega) (by omega)
    rw [show u-(v-1) = d by omega, Nat.sub_add_cancel (by omega : 1 ≤ v)] at g
    exact g
  have corr : d ∣ C+3 ∨ C ≡ 3 [MOD d] := by
    unfold C
    rw [count_range _ len]
    exact balanced_four v od zl zu
  have pair : (∑ t ∈ Icc v u, a t) = B + q * X ∧
      (∑ t ∈ Icc (v+q) (u+q), a t) + q*X = B+q*(u+1-v) := by
    unfold B X
    subst q
    exact paired_sums (by omega) ha (by omega) (by omega)
  rw [len, show q*X = 2*(p*X) by rw [hp,mul_assoc]] at pair
  have first := h v u side.1 side.2.1 (by omega)
  have second := h (v+q) (u+q) (by omega) (by omega) (by omega)
  rw [show u-v+1=d by omega, pair.1] at first
  rw [show u+q-(v+q)+1=d by omega] at second
  have done := twice_signed base corr pair.2 first second
  unfold X at done
  rw [count_range _ len] at done
  dsimp only
  simp only [← Nat.add_assoc]
  exact done

/-- Quantitative bound when every marked start lies before the midpoint.
The leftmost run, which need not have a left flank, uses density. -/
theorem normal_wing {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q : ℕ} (eq : q = 2^(m-1)) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^(m-1)-1)) (Set.Icc 1 (2^(m-1)-1)) ∧
      ∀ k, 1 ≤ k → k < m-1 → ∀ s t, 1 ≤ s → s ≤ 2^(m-1)-1 → 1 ≤ t → t ≤ 2^(m-1)-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    (sym : b = (fun t => a t % q) ∨ b = (fun t => q - a t % q) ∨
      b = (fun t => a (q-t) % q) ∨ b = (fun t => q - a (q-t) % q))
    {l u : ℕ} (sl : 2 ≤ l) (width : l+6 ≤ u) (su : u < 2^(m-1-1))
    (right : ∀ i, u < i → i ≤ q-2 → b i % 3 = i % 3)
    (exactSet : ∀ i, 2 ≤ i → i+2 ≤ q-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ l ≤ i ∧ i ≤ u)) :
    l+14 ≤ u := by
  let p := 2^(m-1-1)
  have hq : q = 2*p := eq.trans (pow_succ_pred (by omega))
  have hp : 16 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1-1)
  have run (i : ℕ) (x : l ≤ i) (y : i ≤ u) : ¬ 3 ∣ b i + b (i+1) + b (i+2) :=
    (exactSet i (by omega) (by omega)).mpr ⟨x,y⟩
  rcases sl.eq_or_lt with side|later
  · by_contra bad
    have bits (i : ℕ) (il : 1 ≤ i) (iu : i ≤ 14) :
        b i % 3 = i % 3 ∨ b i % 3 = (i+2^(m-1)) % 3 := by
      have r := right (i+p) (by omega) (by omega)
      rcases paired_choices (by omega) hb (r:=p) rfl il (by omega) with g|g <;> omega
    obtain ⟨_,z,zl,zu,form⟩ := edge_shape (by omega) hb (u:=u) (by omega) (by omega)
      bits (fun i a c _ => run i (by omega) c) (fun i a c => right i a (by omega))
    obtain ⟨f,hf,hB,proj⟩ := lift_symmetry (by omega) ha h eq sym
    apply no_shift_twelve hm hf hB eq (p:=p) rfl zl zu (L:=6) (K:=0) (by omega)
    intro i il iu
    have val := form i (by omega) (by omega)
    have v := bmem hb.1 (t:=i) (by omega) (by omega)
    rw [proj i (by omega) (by omega), add_zero]
    dsimp only at val
    split at val <;> rename_i cond
    · rw [if_pos cond]
      omega
    · rw [if_neg cond]
      omega
  · have left (i : ℕ) (il : 2 ≤ i) (iu : i < l) : 3 ∣ b i + b (i+1) + b (i+2) := by
      by_contra bad
      have g := (exactSet i il (by omega)).mp bad
      omega
    obtain ⟨_,j,hj,dl,du,limit⟩ := side_profile (by omega) hb (by omega) width su
      left (fun i a c => right i a (by omega)) run
    have g : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    omega

theorem one_wing {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q : ℕ} (eq : q = 2^(m-1)) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^(m-1)-1)) (Set.Icc 1 (2^(m-1)-1)) ∧
      ∀ k, 1 ≤ k → k < m-1 → ∀ s t, 1 ≤ s → s ≤ 2^(m-1)-1 → 1 ≤ t → t ≤ 2^(m-1)-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    (sym : b = (fun t => a t % q) ∨ b = (fun t => a (q-t) % q))
    {l u : ℕ} (sl : 2 ≤ l) (width : l+6 ≤ u) (su : u < 2^(m-1-1))
    (exactSet : ∀ i, 2 ≤ i → i+2 ≤ q-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ l ≤ i ∧ i ≤ u)) :
    l+14 ≤ u := by
  have clean (i : ℕ) (lo : u+1 ≤ i) (hi : i+2 ≤ 2^(m-1)-2) :
      3 ∣ b i + b (i+1) + b (i+2) := by
    by_contra bad
    have g := (exactSet i (by omega) (by omega)).mp bad
    omega
  rcases right_flank (by omega) hb (p:=2^(m-1-1)) rfl (by omega) su clean with right|right
  · apply normal_wing hm ha h eq hb ?_ sl width su (fun i a c => right i a (by omega)) exactSet
    rcases sym with s|s
    · exact Or.inl s
    · exact Or.inr (Or.inr (Or.inl s))
  · have hc := iso_compl hb
    rw [Nat.sub_add_cancel (show 1 ≤ 2^(m-1) from Nat.pow_pos (by decide : 0 < 2))] at hc
    refine normal_wing hm ha h eq hc ?_ sl width su (fun i a c => right i a (by omega)) ?_
    · rcases sym with s|s
      · right
        left
        rw [s, eq]
      · right
        right
        right
        rw [s, eq]
    · intro i il iu
      exact (not_congr (complement_triple hb.1 il (by omega))).trans (exactSet i il iu)

/-- A single interval of at least seven nonzero projected triples
wholly to one side has at least fifteen, including at the outer boundary. -/
theorem wing_width {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q l u : ℕ} (eq : q = 2^(m-1)) (sl : 2 ≤ l) (width : l+6 ≤ u) (su : u+2 ≤ q-2)
    (bound : u < 2^(m-1-1) ∨ 2^(m-1-1) ≤ l+1)
    (exactSet : ∀ i, 2 ≤ i → i+2 ≤ q-2 →
      ((¬ 3 ∣ a i % q + a (i+1) % q + a (i+2) % q) ↔ l ≤ i ∧ i ≤ u)) :
    l+14 ≤ u := by
  subst q
  have bar := isIso_bar (by omega : 2 ≤ m) ha
  rcases bound with g|g
  · exact one_wing hm ha h rfl bar (Or.inl rfl) sl width g exactSet
  have rev := iso_rev bar
  rw [show 2^(m-1)-1+1=2^(m-1) by omega] at rev
  let Q := 2^(m-1)
  have hq : Q = 2*2^(m-1-1) := pow_succ_pred (by omega)
  suffices Q-u-2+14 ≤ Q-l-2 by omega
  refine one_wing hm ha h (q:=Q) rfl rev (Or.inr rfl)
    (by omega) (by omega) (by omega) ?_
  intro i il iu
  have e := exactSet (Q-i-2) (by omega) (by omega)
  rw [show Q-i-2+1=Q-(i+1) by omega, show Q-i-2+2=Q-i by omega] at e
  change (¬ 3 ∣ a (Q-i)%Q + a (Q-(i+1))%Q + a (Q-(i+2))%Q) ↔ _
  rw [show Q-(i+2)=Q-i-2 by omega]
  rw [show a (Q-i)%Q + a (Q-(i+1))%Q + a (Q-i-2)%Q =
          a (Q-i-2)%Q + a (Q-(i+1))%Q + a (Q-i)%Q by omega]
  exact e.trans (by omega)

/- The two ends can meet the midpoint in the quotient only in
a small set of patterns. Four sign tests suffice at order sixteen. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2800 in
theorem cut_sixteen {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^4-1)) (Set.Icc 1 (2^4-1)) ∧
      ∀ j, 1 ≤ j → j < 4 → ∀ s t, 1 ≤ s → s ≤ 2^4-1 → 1 ≤ t → t ≤ 2^4-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {R S : ℕ} (lo : 4 ≤ R+S) (hi : R+S ≤ 11) (side : S ≤ R)
    (pos : ∀ i, 4 ≤ i → i ≤ 6 → b i%3=i%3 ∨ b i%3=(i+16)%3)
    (neg : b 13%3=13%3 ∨ (b 13+16)%3=13%3)
    (prop : ∀ i, 2 ≤ i → i ≤ 12 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i ≤ R ∨ 14 ≤ i+S)) :
    (8 ≤ R ∧ S ≤ 1) ∨
      (b 2%3=2 ∧ b 3%3=1 ∧ b 14%3=2 ∧ (b 1%3=2 ∨ b 13%3=0 ∧ 2 ≤ S)) := by
  let test (v : ℕ → ℕ) :=
    ((List.range 3).all fun j =>
       let i := j+4
       decide (v i%3=i%3 ∨ v i%3=(i+16)%3)) &&
    decide (v 13%3=13%3 ∨ (v 13+16)%3=13%3) &&
    ((List.range 12).any fun r =>
      (List.range 6).any fun s =>
        decide (4 ≤ r+s ∧ r+s ≤ 11 ∧ s ≤ r ∧ ¬ (8 ≤ r ∧ s ≤ 1)) &&
        decide (¬ (v 2%3=2 ∧ v 3%3=1 ∧ v 14%3=2 ∧ (v 1%3=2 ∨ v 13%3=0 ∧ 2 ≤ s))) &&
        (List.range 11).all fun j =>
          let i := j+2
          decide ((¬ 3 ∣ v i + v (i+1) + v (i+2)) ↔ i ≤ r ∨ 14 ≤ i+s))
  obtain ⟨v,read,cert⟩ := inspect16 hb test (by decide +kernel)
  by_contra bad
  suffices test v = true by rw [cert] at this; contradiction
  unfold test
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, ?_⟩, ?_⟩
  · intro j hj
    have g := List.mem_range.mp hj
    dsimp only
    rw [decide_eq_true_eq, read (j+4) (by omega) (by omega)]
    exact pos _ (by omega) (by omega)
  · rw [decide_eq_true_eq, read 13 (by decide) (by decide)]
    exact neg
  · refine List.any_eq_true.mpr ⟨R, List.mem_range.mpr (by omega), ?_⟩
    refine List.any_eq_true.mpr ⟨S, List.mem_range.mpr (by omega), ?_⟩
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩, List.all_eq_true.mpr ?_⟩
    · exact decide_eq_true ⟨lo,hi,side,fun h => bad (Or.inl h)⟩
    · rw [decide_eq_true_eq, read 2 (by decide) (by decide), read 3 (by decide) (by decide),
        read 14 (by decide) (by decide), read 1 (by decide) (by decide), read 13 (by decide) (by decide)]
      exact fun h => bad (Or.inr h)
    · intro j hj
      have g := List.mem_range.mp hj
      dsimp only
      rw [decide_eq_true_eq, read (j+2) (by omega) (by omega),
        read (j+2+1) (by omega) (by omega), read (j+2+2) (by omega) (by omega)]
      exact prop _ (by omega) (by omega)

/-- Without simultaneous marks the projection has the union of the
two sets of starts. -/
theorem union_mark {m : ℕ} (hm : 2 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {p i : ℕ} (ep : p = 2^(m-1)) (l : 1 ≤ i) (u : i+2 < p)
    (apart : 3 ∣ b i + b (i+1) + b (i+2) ∨
             3 ∣ b (i+p) + b (i+p+1) + b (i+p+2)) :
    (¬ 3 ∣ b i%p + b (i+1)%p + b (i+2)%p) ↔
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ∨
       (¬ 3 ∣ b (i+p) + b (i+p+1) + b (i+p+2))) := by
  have a := paired_image_sum hm hb ep l (by omega)
  have c := paired_image_sum hm hb ep (t:=i+1) (by omega) (by omega)
  have d := paired_image_sum hm hb ep (t:=i+2) (by omega) u
  rw [show i+1+p=i+p+1 by omega] at c
  rw [show i+2+p=i+p+2 by omega] at d
  omega

/-- Descend the two end intervals to order sixteen. A long clean
middle separates each end from its translate throughout the descent. -/
theorem cut_down {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {R S : ℕ} (lo : 4 ≤ R+S) (hi : R+S ≤ 11) (side : S ≤ R)
    (flat : ∀ i, R < i → i+S < 2^m → i ≤ 2^m-2 → b i%3=i%3)
    (prop : ∀ i, 2 ≤ i → i ≤ 2^m-4 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i ≤ R ∨ 2^m-2 ≤ i+S))
    (pos : ∀ i, 4 ≤ i → i ≤ 6 → b i%3=i%3 ∨ b i%3=(i+2^m)%3)
    (neg : b (2^m-3)%3=(2^m-3)%3 ∨ (b (2^m-3)+2^m)%3=(2^m-3)%3) :
    (8 ≤ R ∧ S ≤ 1) ∨
      (b 2%3=2 ∧ b 3%3=2^m%3 ∧ b (2^m-2)%3=(2^m-2)%3 ∧
       (b 1%3=(1+2^m)%3 ∨ b (2^m-3)%3=0 ∧ 2 ≤ S)) := by
  induction m using Nat.strong_induction_on generalizing b with
  | h m ih =>
    rcases hm.eq_or_lt with em|gt
    · subst m
      exact cut_sixteen hb lo hi side pos neg prop
    let p := 2^(m-1)
    have hn : 2^m = 2*p := pow_succ_pred (by omega)
    have hp : 16 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
    have pair (i : ℕ) (l : 1 ≤ i) (u : i < p) :
        b i + b (i+p) = 2*(b i%p)+p := paired_image_sum (by omega) hb rfl l u
    have early (i : ℕ) (l : 1 ≤ i) (u : i ≤ 6) :
        3 ∣ b i + b i%p + i := by
      have a := flat (i+p) (by omega) (by omega) (by omega)
      have d := pair i l (by omega)
      omega
    have late (i : ℕ) (l : p-3 ≤ i) (u : i < p) :
        3 ∣ b (i+p) + b i%p + (i+p+p) := by
      have a := flat i (by omega) (by omega) (by omega)
      have d := pair i (by omega) u
      omega
    have mid :
        (8 ≤ R ∧ S ≤ 1) ∨
          (b 2%p%3=2 ∧ b 3%p%3=p%3 ∧ b (p-2)%p%3=(p-2)%3 ∧
           (b 1%p%3=(1+p)%3 ∨ b (p-3)%p%3=0 ∧ 2 ≤ S)) := by
      refine ih (m-1) (by omega) (by omega) (isIso_bar (by omega) hb) ?_ ?_ ?_ ?_
      · intro i l h r
        change i+S<p at h
        change i ≤ p-2 at r
        change b i%p%3=i%3
        have a := flat i l (by omega) (by omega)
        have c := flat (i+p) (by omega) (by omega) (by omega)
        have g := pair i (by omega) (by omega)
        omega
      · intro i l r
        change i ≤ p-4 at r
        have a := prop i l (by omega)
        have c := prop (i+p) (by omega) (by omega)
        have g := union_mark (by omega) hb (p:=p) rfl (i:=i) (by omega) (by omega) (by omega)
        exact g.trans (by omega)
      · intro i l r
        change b i%p%3=i%3 ∨ b i%p%3=(i+p)%3
        have a := flat (i+p) (by omega) (by omega) (by omega)
        rcases pair_values (by omega) hb (p:=p) rfl (i:=i) (by omega) (by omega) with h|h <;> omega
      · change b (p-3)%p%3=(p-3)%3 ∨ (b (p-3)%p+p)%3=(p-3)%3
        have a := flat (p-3) (by omega) (by omega) (by omega)
        rcases pair_values (by omega) hb (p:=p) rfl (i:=p-3) (by omega) (by omega) with h|h <;> omega
    rcases mid with done|⟨a,c,d,e⟩
    · exact Or.inl done
    have g1 := early 1 (by decide) (by decide)
    have g2 := early 2 (by decide) (by decide)
    have g3 := early 3 (by decide) (by decide)
    have g4 := late (p-2) (by omega) (by omega)
    have g5 := late (p-3) le_rfl (by omega)
    rw [show p-2+p=2^m-2 by omega] at g4
    rw [show p-3+p=2^m-3 by omega] at g5
    right
    exact ⟨by omega,by omega,by omega,by omega⟩

/-- The projection of a central run has one interval at each end.
The two sets do not overlap since the original run is short. -/
theorem split_ends {m : ℕ} (hm : 2 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {p R S : ℕ} (ep : p = 2^(m-1)) (room : R+S+3 ≤ p)
    (run : ∀ i, 2 ≤ i → i ≤ 2^m-4 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ p-2 ≤ i+S ∧ i ≤ p+R)) :
    ∀ i, 2 ≤ i → i ≤ p-4 →
      ((¬ 3 ∣ b i%p + b (i+1)%p + b (i+2)%p) ↔ i ≤ R ∨ p-2 ≤ i+S) := by
  have hn : 2^m = 2*p := ep ▸ pow_succ_pred (m:=m) (by omega)
  intro i l u
  have left := run i l (by omega)
  have right := run (i+p) (by omega) (by omega)
  have g := union_mark hm hb ep (i:=i) (by omega) (by omega) (by omega)
  exact g.trans (by omega)

/-- A clean middle strip containing a pair of sibling sites has slope
one or minus one. Its midpoint fixes the additive constant. -/
theorem middle_line {m : ℕ} (hm : 3 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {R S : ℕ} (lo : 2 ≤ R) (room : R+S+3 ≤ 2^(m-1))
    (prop : ∀ i, 2 ≤ i → i ≤ 2^m-4 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i ≤ R ∨ 2^m-2 ≤ i+S)) :
    (∀ i, R < i → i+S < 2^m → i ≤ 2^m-2 → b i%3=i%3) ∨
    (∀ i, R < i → i+S < 2^m → i ≤ 2^m-2 → (2^m-b i)%3=i%3) := by
  let r := 2^(m-1)
  have hn : 2^m = 2*r := pow_succ_pred (by omega)
  have mid : b r = r := a_half (by omega) hb
  let w := min (2^m-2) (2^m-S-1)
  have limit : r+R+1 ≤ w := by unfold w; omega
  have top : w ≤ 2^m-2 ∧ w+S < 2^m := by unfold w; omega
  have clean (i : ℕ) (il : R+1 ≤ i) (iu : i+2 ≤ w) :
      3 ∣ b i + b (i+1) + b (i+2) := by
    by_contra bad
    have a := (prop i (by omega) (by omega)).mp bad
    omega
  have line (f : ℕ → ℕ) (zero : ∀ i, R+1 ≤ i → i+2 ≤ w → 3 ∣ f i + f (i+1) + f (i+2))
      (atR : f r = r) (slope : (b (r+1)+2*b r)%3=(f (r+1)+2*f r)%3) :
      ∀ i, R+1 ≤ i → i ≤ w → b i%3=f i%3 :=
    match_clean_interval b f (by omega) (by omega) (by omega) (by omega) clean zero
      (congrArg (fun i => i%3) (mid.trans atR.symm)) slope
  rcases three_residues (r:=r) (by omega) (b (r+1)) with a|a|a
  · unfold Nat.ModEq at a
    have flat := line (fun _ => r) (by intros; omega) rfl (by omega)
    have x := flat (R+1) le_rfl (by omega)
    have y := flat (R+1+r) (by omega) (by omega)
    have z : ¬ 3 ∣ r := fun bad =>
      (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
    rcases paired_choices (by omega) hb (r:=r) rfl (i:=R+1) (by omega) (by omega) with h|h <;> omega
  · unfold Nat.ModEq at a
    have id := line (fun i => i) (fun i _ _ => triple_line i) rfl (by omega)
    exact Or.inl (fun i l t u => id i l (by unfold w; omega))
  · unfold Nat.ModEq at a
    have rev := line (fun i => 2^m-i) (by intros; omega) (by omega) (by omega)
    right
    intro i l t u
    have g := rev i l (by unfold w; omega)
    change b i%3=(2^m-i)%3 at g
    have v := bmem hb.1 (t:=i) (by omega) (by omega)
    omega

/-- Choose the output sign so the middle strip in the projection
has the identity residue. -/
theorem center_sign {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {p R S : ℕ} (ep : p = 2^(m-1)) (lo : 2 ≤ R) (room : R+S+3 ≤ 2^(m-1-1))
    (run : ∀ i, 2 ≤ i → i ≤ 2^m-4 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ p-2 ≤ i+S ∧ i ≤ p+R)) :
    (∀ i, R < i → i+S < p → i ≤ p-2 → b i%p%3=i%3) ∨
    (∀ i, R < i → i+S < p → i ≤ p-2 → (2^m-b i)%p%3=i%3) := by
  subst p
  let p := 2^(m-1)
  have hn : 2^m = 2*p := pow_succ_pred (by omega)
  have hp : p = 2*2^(m-1-1) := pow_succ_pred (by omega)
  have c := isIso_bar (by omega : 2 ≤ m) hb
  have shape := split_ends (by omega) hb (p:=p) rfl (R:=R) (S:=S) (by omega) run
  rcases middle_line (by omega) c lo room shape with h|h
  · exact Or.inl h
  · right
    intro i l t u
    have z := h i l t u
    change (p-b i%p)%3=i%3 at z
    have v := bmem hb.1 (t:=i) (by omega) (by omega)
    have w := bmem c.1 (t:=i) (by omega) (by omega)
    have same := residue_sum_compl hn (x:=b i) (by omega) (by omega) w.1
    rw [show 2^m-1+1=2^m by omega] at same
    change (2^m-b i)%p%3=i%3
    omega

/-- When a translated site is on the identity line, a lower site
has a nonnegative colour and an upper site a nonpositive one. -/
theorem pair_colour {m : ℕ} (hm : 2 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {r i : ℕ} (er : r = 2^(m-1)) (il : 1 ≤ i) (iu : i < r) :
    (b (i+r)%3=(i+r)%3 → (b i%3=i%3 ∨ b i%3=(i+2^m)%3)) ∧
    (b i%3=i%3 → (b (i+r)%3=(i+r)%3 ∨ (b (i+r)+2^m)%3=(i+r)%3)) := by
  have hn : 2^m = 2*r := er ▸ pow_succ_pred (m:=m) (by omega)
  rcases paired_choices hm hb er il iu with g|g <;> omega

/-- Equal projected residues on three sites imply the same choice of
lift whenever the lifted triple has zero sum modulo three. -/
theorem along {p i x y z : ℕ}
    (x0 : x%3=i%3 ∨ x%3=(i+p)%3)
    (y0 : y%3=(i+1)%3 ∨ y%3=(i+1+p)%3)
    (z0 : z%3=(i+2)%3 ∨ z%3=(i+2+p)%3)
    (clean : 3 ∣ x+y+z) : (y+2*x)%3 = 1 := by
  omega

/-- The only possible clean flanks are those of the half-period
translation. The other choice would erase the first surviving mark. -/
theorem bent_flanks {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {p R S : ℕ} (ep : p = 2^(m-1)) (lo : 2 ≤ R) (room : R+S+3 ≤ 2^(m-1-1))
    (run : ∀ i, 2 ≤ i → i ≤ 2^m-4 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ p-2 ≤ i+S ∧ i ≤ p+R))
    (flat : ∀ i, R < i → i+S < p → i ≤ p-2 → b i%p%3=i%3) :
    (∀ i, 2 ≤ i → i+S < p → b i%3=(i+p)%3) ∧
      (∀ i, R < i → i ≤ p-2 → b (i+p)%3=i%3) := by
  let r := 2^(m-1-1)
  have hn : 2^m = 2*p := ep ▸ pow_succ_pred (m:=m) (by omega)
  have hp : p = 2*r := ep.trans (pow_succ_pred (by omega))
  have nz : ¬ 3 ∣ p := by
    rw [ep]
    exact fun bad => (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
  have left (i : ℕ) (l : 2 ≤ i) (u : i+2 ≤ p-S-1) : 3 ∣ b i + b (i+1) + b (i+2) := by
    by_contra bad
    have g := (run i l (by omega)).mp bad
    omega
  have high (i : ℕ) (l : R+1 ≤ i) (u : i+2 ≤ p-2) :
      3 ∣ b (i+p) + b (i+1+p) + b (i+2+p) := by
    rw [show i+1+p=i+p+1 by omega, show i+2+p=i+p+2 by omega]
    by_contra bad
    have g := (run (i+p) (by omega) (by omega)).mp bad
    omega
  have choices (i : ℕ) (l : r ≤ i) (u : i ≤ r+2) :
      (b i%3=i%3 ∨ b i%3=(i+p)%3) ∧ (b (i+p)%3=i%3 ∨ b (i+p)%3=(i+p)%3) := by
    have a := flat i (by omega) (by omega) (by omega)
    rcases pair_values (by omega) hb ep (i:=i) (by omega) (by omega) with h|h <;> omega
  obtain ⟨x,X⟩ := choices r le_rfl (by omega)
  obtain ⟨y,Y⟩ := choices (r+1) (by omega) (by omega)
  obtain ⟨z,Z⟩ := choices (r+2) (by omega) le_rfl
  have a := along x y z (left r (by omega) (by omega))
  have c := along X Y Z (high r (by omega) (by omega))
  have off : b r%3=(r+p)%3 := by
    rcases x with h|h
    · exfalso
      have g : b R%3=R%3 :=
        match_clean_interval b (fun i => i) (by omega) (by omega) (r:=r) (by omega) (by omega)
          left (fun i _ _ => triple_line i) h (by omega) R lo (by omega)
      have f1 := flat (R+1) (by omega) (by omega) (by omega)
      have f2 := flat (R+2) (by omega) (by omega) (by omega)
      have ciso := isIso_bar (by omega : 2 ≤ m) hb
      have e0 : b R%p%3=R%3 ∨ b R%p%3=(R+p)%3 := by
        subst p
        exact (pair_colour (by omega) ciso (r:=r) rfl (i:=R) (by omega) (by omega)).1
          (flat (R+r) (by omega) (by omega) (by omega))
      have clean : b R%p%3=R%3 := by
        rcases pair_values (by omega) hb ep (i:=R) (by omega) (by omega) with e|e <;> omega
      have shape := split_ends (by omega) hb ep (R:=R) (S:=S) (by omega) run
      exact (shape R lo (by omega)).mpr (Or.inl le_rfl) (by omega)
    · exact h
  have flip : b (r+p)%3=r%3 := by
    have f := flat r (by omega) (by omega) (by omega)
    rcases pair_values (by omega) hb ep (i:=r) (by omega) (by omega) with e|e <;> omega
  constructor
  · intro i l u
    exact match_clean_interval b (fun j => j+p) (by omega) (by omega) (r:=r) (by omega)
      (by omega) left (by intros; omega) off (by omega) i l (by omega)
  · intro i l u
    exact match_clean_interval (fun j => b (j+p)) (fun j => j) (d:=r) (by omega) (by omega)
      (r:=r) (by omega) (by omega) high (fun j _ _ => triple_line j) flip (by omega) i l u

/-- Four central triples rule out the residual exceptional colours.
There is one possible extra triple on the left. -/
theorem center_four {p A B C D E F : ℕ} (nz : ¬ 3 ∣ p)
    (bb : B%3=(2*p-2)%3) (ee : E%3=2) (ff : F%3=(2*p)%3)
    (h0 : ¬ 3 ∣ B+C+p) (h1 : ¬ 3 ∣ C+p+D) (h2 : ¬ 3 ∣ p+D+E) (h3 : ¬ 3 ∣ D+E+F)
    (extra : D%3 ≠ 1 ∨ (A%3=0 ∧ ¬ 3 ∣ A+B+C)) : False := by
  rcases (show p%3=1 ∨ p%3=2 by omega) with e|e <;> omega

/-- For a central run with the longer part on the right, only the two
large right-hand offsets from the small projection can remain. -/
theorem center_offsets {m : ℕ} (hm : 6 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {p R S : ℕ} (ep : p = 2^(m-1)) (lo : 4 ≤ R+S) (hi : R+S ≤ 11) (side : S ≤ R)
    (run : ∀ i, 2 ≤ i → i ≤ 2^m-4 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ p-2 ≤ i+S ∧ i ≤ p+R))
    (flat : ∀ i, R < i → i+S < p → i ≤ p-2 → b i%p%3=i%3)
    (left : ∀ i, 2 ≤ i → i+S < p → b i%3=(i+p)%3)
    (right : ∀ i, R < i → i ≤ p-2 → b (i+p)%3=i%3) :
    8 ≤ R ∧ S ≤ 1 := by
  let r := 2^(m-1-1)
  have hn : 2^m = 2*p := ep ▸ pow_succ_pred (m:=m) (by omega)
  have hp : p = 2*r := ep.trans (pow_succ_pred (by omega))
  have hr : 16 ≤ r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1-1)
  have nz : ¬ 3 ∣ p := by
    rw [ep]
    exact fun bad => (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
  have marks := split_ends (by omega) hb ep (R:=R) (S:=S) (by omega) run
  have iso := isIso_bar (by omega : 2 ≤ m) hb
  have shape :
      (8 ≤ R ∧ S ≤ 1) ∨
      (b 2%p%3=2 ∧ b 3%p%3=p%3 ∧ b (p-2)%p%3=(p-2)%3 ∧
       (b 1%p%3=(1+p)%3 ∨ b (p-3)%p%3=0 ∧ 2 ≤ S)) := by
    subst p
    refine cut_down (by omega) iso lo hi side flat marks ?_ ?_
    · intro i l u
      exact (pair_colour (by omega) iso (r:=r) rfl (i:=i) (by omega) (by omega)).1
        (flat (i+r) (by omega) (by omega) (by omega))
    · have h := (pair_colour (by omega) iso (r:=r) rfl (i:=r-3) (by omega) (by omega)).2
        (flat (r-3) (by omega) (by omega) (by omega))
      rwa [show r-3+r=2^(m-1)-3 by omega] at h
  rcases shape with done|⟨two,three,minus,extra⟩
  · exact done
  have mark (i : ℕ) (l : p-2 ≤ i+S) (u : i ≤ p+R) :
      ¬ 3 ∣ b i + b (i+1) + b (i+2) :=
    (run i (by omega) (by omega)).mpr ⟨l,u⟩
  have t (i : ℕ) (l : 1 ≤ i) (u : i < p) :
      b i + b (i+p) = 2*(b i%p)+p := paired_image_sum (by omega) hb ep l u
  have a := mark (p-2) (by omega) (by omega)
  have d := mark (p-1) (by omega) (by omega)
  have e := mark p (by omega) (by omega)
  have f := mark (p+1) (by omega) (by omega)
  have mid : b p = p := by rw [ep]; exact a_half (by omega) hb
  rw [show p-2+1=p-1 by omega,show p-2+2=p by omega,mid] at a
  rw [show p-1+1=p by omega,show p-1+2=p+1 by omega,mid] at d
  rw [mid] at e
  rw [show p+1+1=p+2 by omega,show p+1+2=p+3 by omega] at f
  exfalso
  refine center_four (A:=b (p-3)) nz ?_ ?_ ?_ a d e f ?_
  · have x := right (p-2) (by omega) le_rfl
    have y := t (p-2) (by omega) (by omega)
    omega
  · have x := left 2 le_rfl (by omega)
    have y := t 2 (by decide) (by omega)
    rw [Nat.add_comm 2 p] at y
    omega
  · have x := left 3 (by decide) (by omega)
    have y := t 3 (by decide) (by omega)
    rw [Nat.add_comm 3 p] at y
    omega
  · rcases extra with h|⟨h,more⟩
    · left
      have xv := pair_values (by omega) hb ep (i:=1) (by decide) (by omega)
      rw [Nat.add_comm 1 p] at xv
      omega
    · right
      have x := right (p-3) (by omega) (by omega)
      have y := t (p-3) (by omega) (by omega)
      have weak := mark (p-3) (by omega) (by omega)
      rw [show p-3+1=p-2 by omega,show p-3+2=p-1 by omega] at weak
      exact ⟨by omega,weak⟩

/-- The narrow central case forces a translating pattern of period four. -/
theorem center_normal {m : ℕ} (hm : 6 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {p R S : ℕ} (ep : p = 2^(m-1)) (lo : 4 ≤ R+S) (hi : R+S ≤ 11) (side : S ≤ R)
    (run : ∀ i, 2 ≤ i → i ≤ 2^m-4 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ p-2 ≤ i+S ∧ i ≤ p+R))
    (flat : ∀ i, R < i → i+S < p → i ≤ p-2 → b i%p%3=i%3) :
    ∃ z : ℕ, 1 ≤ z ∧ z ≤ 3 ∧ ∀ i, 2 ≤ i → i ≤ p-2 →
      b i + (if i%4=0 ∨ i%4=z then 0 else 12) = i+p := by
  subst p
  let p := 2^(m-1)
  let r := 2^(m-1-1)
  have hp : p = 2*r := pow_succ_pred (by omega)
  have hr : 16 ≤ r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1-1)
  have nz : ¬ 3 ∣ p :=
    fun bad => (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
  obtain ⟨left,right⟩ := bent_flanks (by omega) hb (p:=p) rfl (R:=R) (S:=S)
    (by omega) (by omega) run flat
  obtain ⟨rl,su⟩ := center_offsets hm hb (p:=p) rfl lo hi side run flat left right
  have ends := split_ends (by omega) hb (p:=p) rfl (R:=R) (S:=S) (by omega) run
  have iso := isIso_bar (by omega : 2 ≤ m) hb
  have bits (i : ℕ) (l : 1 ≤ i) (u : i ≤ 14) :
      b i%p%3=i%3 ∨ b i%p%3=(i+p)%3 :=
    (pair_colour (by omega) iso (r:=r) rfl (i:=i) l (by omega)).1
      (flat (i+r) (by omega) (by omega) (by omega))
  obtain ⟨_, z, zl, zu, form⟩ := edge_shape (by omega) iso rl (by omega) bits
    (fun i l u _ => (ends i l (by omega)).mpr (Or.inl u))
    (fun i l u => flat i l (by omega) u)
  refine ⟨z,zl,zu,?_⟩
  intro i l u
  have x := form i (by omega) (by omega)
  have y := pair_values (by omega) hb (p:=p) rfl (i:=i) (by omega) (by omega)
  have a := left i l (by omega)
  change b i%p + (if i%4=0 ∨ i%4=z then 0 else 12) = i ∨
    b i%p + (if i%4=0 ∨ i%4=z then 0 else 12) = i+p at x
  split at x <;> rename_i cond
  · rw [if_pos cond]
    omega
  · rw [if_neg cond]
    omega

theorem center_pattern {m : ℕ} (hm : 6 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {p R S : ℕ} (ep : p = 2^(m-1)) (lo : 4 ≤ R+S) (hi : R+S ≤ 11) (side : S ≤ R)
    (run : ∀ i, 2 ≤ i → i ≤ 2^m-4 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ p-2 ≤ i+S ∧ i ≤ p+R)) :
    ∃ c : ℕ → ℕ, (c = b ∨ c = fun i => 2^m-b i) ∧
      ∃ z : ℕ, 1 ≤ z ∧ z ≤ 3 ∧ ∀ i, 2 ≤ i → i ≤ p-2 →
        c i + (if i%4=0 ∨ i%4=z then 0 else 12) = i+p := by
  have hr : 16 ≤ 2^(m-1-1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1-1)
  rcases center_sign (by omega) hb ep (R:=R) (S:=S) (by omega) (by omega) run with f|f
  · exact ⟨b,Or.inl rfl,center_normal hm hb ep lo hi side run f⟩
  · have hc := iso_compl hb
    rw [Nat.sub_add_cancel (show 1 ≤ 2^m from Nat.pow_pos (by decide : 0 < 2))] at hc
    refine ⟨_,Or.inr rfl,center_normal hm hc ep lo hi side ?_ f⟩
    intro i il iu
    exact (not_congr (complement_triple hb.1 il (by omega))).trans (run i il iu)

/-- A clean flank is periodic modulo three. -/
theorem clean_period (b : ℕ → ℕ) {l u : ℕ}
    (h : ∀ i, l ≤ i → i+2 ≤ u → 3 ∣ b i + b (i+1) + b (i+2))
    {x y : ℕ} (xl : l ≤ x) (xu : x ≤ u) (yl : l ≤ y) (yu : y ≤ u)
    (p : x%3=y%3) : b x%3=b y%3 := by
  have mono (i j : ℕ) (li : l ≤ i) (ij : i ≤ j) (ju : j ≤ u)
      (eq : i%3=j%3) : b i%3=b j%3 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases ij.eq_or_lt with rfl|lt
      · rfl
      have left := h (j-3) (by omega) (by omega)
      have right := h (j-2) (by omega) (by omega)
      rw [show j-3+1=j-2 by omega, show j-3+2=j-1 by omega] at left
      rw [show j-2+1=j-1 by omega, show j-2+2=j by omega] at right
      exact (ih (j-3) (by omega) (by omega) (by omega) (by omega)).trans (by omega)
  rcases le_total x y with hxy|hyx
  · exact mono x y xl hxy yu p
  exact (mono y x yl hyx xu p.symm).symm

/-- For the order 32 base case three independent lift choices suffice.
The overlap of the two clean flanks determines a common choice there. -/
theorem read32 {b v : ℕ → ℕ} {R S : ℕ} (lo : 4 ≤ R+S) (hi : R+S ≤ 11) (side : S ≤ R)
    (mid : b 16 = 16)
    (pairs : ∀ i, 1 ≤ i → i ≤ 15 →
      (b i = v i ∧ b (i+16) = v i+16) ∨ (b i = v i+16 ∧ b (i+16) = v i))
    (run : ∀ i, 2 ≤ i → i ≤ 28 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ 14 ≤ i+S ∧ i ≤ 16+R)) :
  let build (v : ℕ → ℕ) (r s f x y : ℕ) (i : ℕ) :=
    let t := i%16
    let j := r+1+((t+15-(r+1))%3)
    let bit := if t=1 then x else if t=15 then y else
      if t ≤ 15-s then
        if v t%3 = (v j + 16*f)%3 then 0 else 1
      else
        if v t%3 = (v j + 16*(1-f))%3 then 1 else 0
    if i=16 then 16 else v t + 16*(if i<16 then bit else 1-bit)
  ∃ f x y : ℕ, f < 2 ∧ x < 2 ∧ y < 2 ∧ ∀ i, 2 ≤ i → i ≤ 30 →
    build v R S f x y i = b i := by
  intro build
  have cleanL (i : ℕ) (l : 2 ≤ i) (u : i+2 ≤ 15-S) :
      3 ∣ b i + b (i+1) + b (i+2) := by
    by_contra bad
    have e := (run i l (by omega)).mp bad
    omega
  have cleanR (i : ℕ) (l : R+1 ≤ i) (u : i+2 ≤ 14) :
      3 ∣ b (i+16) + b (i+1+16) + b (i+2+16) := by
    rw [show i+1+16=i+16+1 by omega,show i+2+16=i+16+2 by omega]
    by_contra bad
    have e := (run (i+16) (by omega) (by omega)).mp bad
    omega
  have pick (i : ℕ) (l : 1 ≤ i) (u : i ≤ 15) :
      ∃ f : ℕ, f < 2 ∧ b i = v i + 16*f ∧ b (i+16) = v i + 16*(1-f) := by
    rcases pairs i l u with g|g
    · exact ⟨0,by decide,by omega,by omega⟩
    · exact ⟨1,by decide,by omega,by omega⟩
  obtain ⟨x,xu,xl,xr⟩ := pick 1 (by decide) (by decide)
  obtain ⟨y,yu,yl,yr⟩ := pick 15 (by decide) (by decide)
  let k := R+1
  obtain ⟨f,fu,fl,fr⟩ := pick k (by omega) (by omega)
  have all (j : ℕ) (jl : k ≤ j) (ju : j ≤ k+2) :
      b j = v j + 16*f ∧ b (j+16) = v j + 16*(1-f) := by
    obtain ⟨g,gu,gl,gr⟩ := pick (k+1) (by omega) (by omega)
    obtain ⟨d,du,dl,dr⟩ := pick (k+2) (by omega) (by omega)
    have left := cleanL k (by omega) (by omega)
    have right := cleanR k le_rfl (by omega)
    have same : g=f ∧ d=f := by omega
    rcases (show j=k ∨ j=k+1 ∨ j=k+2 by omega) with rfl|e|e
    · exact ⟨fl,fr⟩
    · rw [e]; omega
    · rw [e]; omega
  let bit (t : ℕ) :=
    let j := R+1+((t+15-(R+1))%3)
    if t=1 then x else if t=15 then y else
      if t ≤ 15-S then
        if v t%3 = (v j + 16*f)%3 then 0 else 1
      else
        if v t%3 = (v j + 16*(1-f))%3 then 1 else 0
  have ok (t : ℕ) (tl : 1 ≤ t) (tu : t ≤ 15) :
      b t = v t + 16*bit t ∧ b (t+16) = v t + 16*(1-bit t) := by
    let j := k+((t+15-k)%3)
    have r := all j (by omega) (by omega)
    have p : t%3=j%3 := by omega
    unfold bit
    dsimp only
    split
    · subst t; exact ⟨xl,xr⟩
    split
    · subst t; exact ⟨yl,yr⟩
    have pair := pairs t tl tu
    by_cases bound : t ≤ 15-S
    · rw [if_pos bound]
      have eq := clean_period b cleanL (x:=t) (y:=j) (by omega) bound (by omega) (by omega) p
      rw [r.1] at eq
      unfold j k at eq
      split <;> omega
    · rw [if_neg bound]
      have eq := clean_period (fun i => b (i+16)) cleanR
        (x:=t) (y:=j) (by omega) (by omega) (by omega) (by omega) p
      rw [r.2] at eq
      unfold j k at eq
      split <;> omega
  refine ⟨f,x,y,fu,xu,yu,?_⟩
  intro i il iu
  change (if i=16 then 16 else v (i%16) + 16*(if i<16 then bit (i%16) else 1-bit (i%16))) = b i
  rcases lt_trichotomy i 16 with h|h|h
  · rw [if_neg (ne_of_lt h), if_pos h, Nat.mod_eq_of_lt h]
    exact (ok i (by omega) (by omega)).1.symm
  · subst i; exact mid.symm
  · rw [if_neg (ne_of_gt h), if_neg (not_lt_of_ge h.le), (ok (i%16) (by omega) (by omega)).2.symm]
    rw [show i%16+16=i by omega]

/- The small central exception. In the projection of order sixteen,
first test the two end intervals. For the remaining candidates recover
the two rows and test four windows of length five or seven. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 3000 in
theorem center32 {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^5-1)) (Set.Icc 1 (2^5-1)) ∧
      ∀ j, 1 ≤ j → j < 5 → ∀ s t, 1 ≤ s → s ≤ 2^5-1 → 1 ≤ t → t ≤ 2^5-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {R S : ℕ} (lo : 4 ≤ R+S) (hi : R+S ≤ 11) (side : S ≤ R)
    (run : ∀ i, 2 ≤ i → i ≤ 28 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ 14 ≤ i+S ∧ i ≤ 16+R))
    (avoid : ∀ i h, 14 ≤ i+S → i+h ≤ 19+R → (h=5 ∨ h=7) →
      ¬ h ∣ ∑ j ∈ range h, b (i+j)) : False := by
  let build (v : ℕ → ℕ) (r s f x y : ℕ) (i : ℕ) :=
    let t := i%16
    let j := r+1+((t+15-(r+1))%3)
    let bit := if t=1 then x else if t=15 then y else
      if t ≤ 15-s then
        if v t%3 = (v j + 16*f)%3 then 0 else 1
      else
        if v t%3 = (v j + 16*(1-f))%3 then 1 else 0
    if i=16 then 16 else v t + 16*(if i<16 then bit else 1-bit)
  let test (v : ℕ → ℕ) :=
    decide (¬ 3 ∣ v 2 + v 3 + v 4) &&
    (List.range 12).any fun r =>
      decide (2 ≤ r) &&
      ((List.range 6).all fun j =>
        let i := j+3
        decide ((¬ 3 ∣ v i + v (i+1) + v (i+2)) ↔ i ≤ r)) &&
      (List.range 6).any fun s =>
        decide (4 ≤ r+s ∧ r+s ≤ 11 ∧ s ≤ r) &&
        ((List.range 4).all fun j =>
          let i := j+9
          decide ((¬ 3 ∣ v i + v (i+1) + v (i+2)) ↔ i ≤ r ∨ 14 ≤ i+s)) &&
        (List.range 2).any fun f =>
        (List.range 2).any fun x =>
        (List.range 2).any fun y =>
          let w := build v r s f x y
          ([2,17,7,16,15,14].all fun i =>
            decide ((¬ 3 ∣ w i + w (i+1) + w (i+2)) ↔ 14 ≤ i+s ∧ i ≤ 16+r)) &&
          ([(14,5),(18,5),(11,7),(13,5)].all fun pair =>
            let i := pair.1
            let h := pair.2
            decide (14 ≤ i+s → i+h ≤ 19+r → ¬ h ∣ ∑ j ∈ range h, w (i+j)))
  have proj := isIso_bar (by decide : 2 ≤ 5) hb
  obtain ⟨v,read,cert⟩ := inspect16 proj test (by decide +kernel)
  have ends := split_ends (by decide) hb (p:=16) rfl (R:=R) (S:=S) (by omega) run
  have profile (i : ℕ) (l : 2 ≤ i) (u : i ≤ 12) :
      (¬ 3 ∣ v i + v (i+1) + v (i+2)) ↔ i ≤ R ∨ 14 ≤ i+S := by
    rw [read i (by omega) (by omega),read (i+1) (by omega) (by omega),
        read (i+2) (by omega) (by omega)]
    exact ends i l u
  have pairs (i : ℕ) (l : 1 ≤ i) (u : i ≤ 15) :
      (b i = v i ∧ b (i+16) = v i+16) ∨ (b i = v i+16 ∧ b (i+16) = v i) := by
    rw [read i l u]
    exact pair_values (by decide) hb (p:=16) rfl l (by omega)
  obtain ⟨f,x,y,hf,hx,hy,val⟩ := read32 lo hi side (a_half (by decide) hb) pairs run
  change ∀ i, 2 ≤ i → i ≤ 30 → build v R S f x y i = b i at val
  suffices test v = true by rw [cert] at this; contradiction
  unfold test
  refine Bool.and_eq_true_iff.mpr ⟨?_,List.any_eq_true.mpr ⟨R,List.mem_range.mpr (by omega),?_⟩⟩
  · exact decide_eq_true ((profile 2 le_rfl (by decide)).mpr (Or.inl (by omega)))
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩,
    List.any_eq_true.mpr ⟨S,List.mem_range.mpr (by omega),?_⟩⟩
  · refine List.all_eq_true.mpr ?_
    intro j hj
    have g := List.mem_range.mp hj
    exact decide_eq_true ((profile (j+3) (by omega) (by omega)).trans (by omega))
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨lo,hi,side⟩,?_⟩,
    List.any_eq_true.mpr ⟨f,List.mem_range.mpr hf,
    List.any_eq_true.mpr ⟨x,List.mem_range.mpr hx,
    List.any_eq_true.mpr ⟨y,List.mem_range.mpr hy,?_⟩⟩⟩⟩
  · refine List.all_eq_true.mpr ?_
    intro j hj
    have g := List.mem_range.mp hj
    exact decide_eq_true (profile (j+9) (by omega) (by omega))
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
  · intro i mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rw [decide_eq_true_eq, val i (by omega) (by omega),val (i+1) (by omega) (by omega),
        val (i+2) (by omega) (by omega)]
    exact run i (by omega) (by omega)
  · rintro ⟨i,h⟩ mem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    dsimp only
    rw [decide_eq_true_eq]
    intro l u
    have ee : ∑ j ∈ range h, build v R S f x y (i+j) = ∑ j ∈ range h, b (i+j) := by
      apply sum_congr rfl
      intro j hj
      have a := mem_range.mp hj
      exact val (i+j) (by omega) (by omega)
    rw [ee]
    exact avoid i h l u (by omega)

/-- Every subblock contained in a stretch of marks inherits the
no-integral-mean test in the projection. -/
theorem run_excludes {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q s d : ℕ} (eq : q = 2^(m-1)) (l : 2 ≤ s) (h2 : 3 ≤ d) (u : s+d ≤ q-1)
    (marks : ∀ i, s ≤ i → i+3 ≤ s+d → ¬ 3 ∣ a i%q + a (i+1)%q + a (i+2)%q) :
    ¬ d ∣ ∑ j ∈ range d, a (s+j)%q := by
  have hn : 2^m = 2*q := eq ▸ pow_succ_pred (m:=m) (by omega)
  have same := span_of_starts (v:=fun i => a i/q) (l:=s) (u:=s+d-3)
    (by omega) (fun i is iu => (paired_window (by omega) ha h eq (s:=i) (by omega)
      (by omega)).mp (marks i is (by omega)))
  have B := h s (s+d-1) l (by omega) (by omega)
  rw [show s+d-1-s+1=d by omega,InteriorDensity.count_range a (d:=d) (by omega)] at B
  have total : ∑ j ∈ range d, a (s+j) = ∑ j ∈ range d, (a (s+j)%q + q*(a s/q)) := by
    apply sum_congr rfl
    intro j hj
    have ju := mem_range.mp hj
    rw [← same (s+j) (by omega) (by omega)]
    exact (Nat.mod_add_div (a (s+j)) q).symm
  rw [total,sum_add_distrib,sum_const, card_range, smul_eq_mul] at B
  intro bad
  exact B (dvd_add bad (dvd_mul_right _ _))

/-- Rule out a central run with four to eleven starts outside the
three that straddle the middle. The longer part is on the right. -/
theorem no_center {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q p R S : ℕ} (eq : q = 2^(m-1)) (ep : p = 2^(m-1-1))
    (lo : 4 ≤ R+S) (hi : R+S ≤ 11) (side : S ≤ R)
    (run : ∀ i, 2 ≤ i → i ≤ q-4 →
      ((¬ 3 ∣ a i%q + a (i+1)%q + a (i+2)%q) ↔ p-2 ≤ i+S ∧ i ≤ p+R)) : False := by
  have proj := isIso_bar (by omega : 2 ≤ m) ha
  rcases hm.eq_or_lt with small|large
  · subst m
    have fq : q = 32 := eq
    have fp : p = 16 := ep
    subst q p
    refine center32 proj lo hi side run ?_
    intro i d l u len
    refine run_excludes (by decide) ha h (q:=32) rfl (by omega) (by omega) (by omega) ?_
    intro j jl ju
    exact (run j (by omega) (by omega)).mpr ⟨by omega,by omega⟩
  · subst q
    obtain ⟨c,hc,z,zl,zu,form⟩ := center_pattern (by omega) proj ep lo hi side run
    have choice : c = (fun t => a t % 2^(m-1)) ∨ c = (fun t => 2^(m-1) - a t % 2^(m-1)) ∨
        c = (fun t => a (2^(m-1)-t) % 2^(m-1)) ∨ c = (fun t => 2^(m-1) - a (2^(m-1)-t) % 2^(m-1)) :=
      hc.imp id Or.inl
    obtain ⟨f,hf,hB,val⟩ := lift_symmetry (by omega) ha h rfl choice
    have hq : 2^(m-1) = 2*p := ep ▸ pow_succ_pred (m:=m-1) (by omega)
    apply no_shift_twelve hm hf hB rfl ep zl zu (L:=0) (K:=p) (by omega)
    intro i il iu
    rw [val i (by omega) (by omega)]
    exact form i (by omega) (by omega)

/-- The interval of marked starts, if it has at least seven elements,
must have at least fifteen. This uses only the support of the projected
triples and the interior no-integral-mean condition. -/
theorem length_fifteen {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q l u : ℕ} (eq : q = 2^(m-1)) (sl : 2 ≤ l) (width : l+6 ≤ u) (su : u+2 ≤ q-2)
    (exactSet : ∀ i, 2 ≤ i → i+2 ≤ q-2 →
      ((¬ 3 ∣ a i % q + a (i+1) % q + a (i+2) % q) ↔ l ≤ i ∧ i ≤ u)) :
    l+14 ≤ u := by
  let p := 2^(m-1-1)
  have hq : q = 2*p := eq.trans (pow_succ_pred (by omega))
  by_cases side : u < p ∨ p ≤ l+1
  · exact wing_width hm ha h eq sl width su side exactSet
  by_contra small
  rcases le_total (p-2-l) (u-p) with g|g
  · refine no_center hm ha h eq (p:=p) rfl (by omega) (by omega) g ?_
    intro i il iu
    exact (exactSet i il (by omega)).trans (by omega)
  obtain ⟨f,hf,hB,val⟩ := lift_symmetry (by omega) ha h eq (c:=fun t => a (q-t)%q)
    (Or.inr (Or.inr (Or.inl rfl)))
  refine no_center hm hf hB eq (p:=p) rfl (by omega) (by omega) g ?_
  intro i il iu
  have e := exactSet (q-i-2) (by omega) (by omega)
  rw [show q-i-2+1=q-(i+1) by omega,show q-i-2+2=q-i by omega] at e
  rw [val i (by omega) (by omega),val (i+1) (by omega) (by omega),val (i+2) (by omega) (by omega)]
  rw [show q-(i+2)=q-i-2 by omega]
  rw [show a (q-i)%q + a (q-(i+1))%q + a (q-i-2)%q =
          a (q-i-2)%q + a (q-(i+1))%q + a (q-i)%q by omega]
  exact e.trans (by omega)

/-- If a step is correct modulo the half order, the residues modulo
three restore the integer step on the clean strip. -/
theorem linear_step {p r x u v c d : ℕ}
    (nz : ¬ 3 ∣ p)
    (proju : u = c ∨ u = c+p) (projv : v = d ∨ v = d+p)
    (step : d = c+r ∨ d+p = c+r)
    (cx : u%3 = x%3) (cy : v%3 = (x+r)%3) : v = u+r := by
  rcases (show p%3=1 ∨ p%3=2 by omega) with g|g <;> omega

/-- A clean rectangle of compared pairs contains the step, possibly
backwards, at a representative of each sibling pair. -/
theorem transport_step {q p r L T : ℕ} (eq : q = 2*p)
    (rp : p=2*r ∨ 3*r ≤ p) (l : 1 ≤ L) (t : 1 ≤ T) (size : L+T ≤ 2*r+1)
    {B : ℕ → ℕ}
    (pair : ∀ i, i < p → B i = B (i+p)+p ∨ B (i+p) = B i+p)
    (bound : ∀ u, u < q → B u < q)
    (strip : ∀ x, L ≤ x → x+r+T ≤ q → B (x+r) = B x+r)
    (i k : ℕ) (il : i < q) (kl : k < q) (h : k=i+r ∨ k+q=i+r) :
    B k = B i+r ∨ B k+q = B i+r := by
  have flip (x y : ℕ) (xu : x < q) (yu : y < q) (alt : x=y+p ∨ y=x+p) :
      B x=B y+p ∨ B y=B x+p := by
    rcases alt with e|e
    · subst x
      exact (pair y (by omega)).symm
    · subst y
      exact pair x (by omega)
  have choose : ∃ x, L ≤ x ∧ x < L+p ∧ (x=i ∨ x=i+p ∨ i=x+p) := by
    by_cases left : i < L
    · exact ⟨i+p,by omega,by omega,Or.inr (Or.inl rfl)⟩
    by_cases right : i < L+p
    · exact ⟨i,by omega,right,Or.inl rfl⟩
    exact ⟨i-p,by omega,by omega,Or.inr (Or.inr (by omega))⟩
  obtain ⟨x,xl,xu,alt⟩ := choose
  have bk := bound k kl
  by_cases good : x+r+T ≤ q
  · have s := strip x xl good
    rcases alt with h|alt
    · rw [show k = x+r by omega,← h,s]
      exact Or.inl rfl
    · have a := flip x i (by omega) il alt
      have b := flip (x+r) k (by omega) kl (by omega)
      omega
  have dim : p = 2*r := by omega
  have s := strip (x-r) (by omega) (by omega)
  rw [show x-r+r=x by omega] at s
  rcases alt with e|alt
  · have b := flip (x-r) k (by omega) kl (by omega)
    rw [← e]
    omega
  · have a := flip x i (by omega) il alt
    rw [show k=x-r by omega]
    omega

/-- A rooted dyadic permutation which has slope one modulo three
on a strip missing at most twice r sites has displacement of period r modulo
the order, for every dyadic r smaller than the order. -/
theorem affine_period {m j : ℕ} (hj : 1 ≤ j) (jm : j < m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {L T r A : ℕ} (er : r = 2^j) (l : 1 ≤ L) (t : 1 ≤ T) (size : L+T ≤ 2*r+1)
    (line : ∀ i, L ≤ i → i+T ≤ 2^m → b i%3=(i+A)%3) :
    let B := fun i => if i=0 then 0 else b i
    ∀ i k, i < 2^m → k < 2^m → (k=i+r ∨ k+2^m=i+r) →
      B k = B i+r ∨ B k+2^m = B i+r := by
  induction m using Nat.strong_induction_on generalizing b with
  | h m ih =>
    intro B
    let p := 2^(m-1)
    have hp : 0 < p := Nat.pow_pos (by decide : 0 < 2)
    have eq : 2^m = 2*p := pow_succ_pred (by omega)
    have val (i : ℕ) (il : 1 ≤ i) : B i = b i := if_neg (by omega)
    have pair (i : ℕ) (u : i < p) : B i = B (i+p)+p ∨ B (i+p) = B i+p := by
      by_cases e : i = 0
      · subst i
        right
        rw [zero_add,val p hp,show B 0=0 by rfl,zero_add]
        exact a_half (by omega) hb
      rw [val i (by omega),val (i+p) (by omega)]
      exact paired_choices (by omega) hb rfl (by omega) u
    rcases (show j=m-1 ∨ j < m-1 by omega) with base|next
    · have same : r=p := er.trans (by rw [base])
      intro i k il kl h
      rcases h with e|e
      · rw [e,same]
        have s := pair i (by omega)
        omega
      · have d : i=k+p := by omega
        rw [d]
        have s := pair k (by omega)
        omega
    have rp : p=2*r ∨ 3*r ≤ p := by
      have d : 2*r=2^(j+1) := by rw [er, pow_succ']
      rcases (show j+1=m-1 ∨ j+2 ≤ m-1 by omega) with e|e
      · left; rw [d,e]
      have d2 : 4*r=2^(j+2) := by rw [pow_succ',← d]; omega
      have t : 4*r ≤ p := d2 ▸ Nat.pow_le_pow_right (by decide) e
      omega
    have nz : ¬ 3 ∣ p :=
      fun bad => (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
    let c := fun t => b t%p
    let C := fun i => if i=0 then 0 else c i
    have clean (i : ℕ) (il : L ≤ i) (iu : i+T ≤ p) : c i%3=(i+A)%3 := by
      have v := pair_values (by omega) hb (p:=p) rfl (i:=i) (by omega) (by omega)
      have s := line i il (by omega)
      have f := line (i+p) (by omega) (by omega)
      change b i%p%3=(i+A)%3
      omega
    have lower := ih (m-1) (by omega) next (isIso_bar (by omega) hb) clean
    have lift (x : ℕ) (xl : 1 ≤ x) (xu : x < 2^m) :
        ∃ i, i < p ∧ (x=i ∨ x=i+p) ∧ C i < p ∧ (b x=C i ∨ b x=C i+p) := by
      have v (i : ℕ) (il : 1 ≤ i) (iu : i < p) : C i = b i%p ∧ C i < p := by
        have a : C i = b i%p := if_neg (by omega)
        exact ⟨a, a.symm ▸ Nat.mod_lt _ hp⟩
      rcases lt_trichotomy x p with h|h|h
      · have w := v x xl h
        have s := pair_values (by omega) hb (p:=p) rfl xl h
        exact ⟨x,h,Or.inl rfl,w.2,by omega⟩
      · subst x
        have mid : b p=p := a_half (by omega) hb
        exact ⟨0,hp,Or.inr (by omega),by exact hp,Or.inr (by simpa [C] using mid)⟩
      · let i := x-p
        have w := v i (by omega) (by omega)
        have s := pair_values (by omega) hb (p:=p) rfl (i:=i) (by omega) (by omega)
        rw [show i+p=x by omega] at s
        exact ⟨i,by omega,Or.inr (by omega),w.2,by omega⟩
    have bound (u : ℕ) (hu : u < 2^m) : B u < 2^m := by
      by_cases e : u=0
      · subst u; exact Nat.pow_pos (by decide : 0 < 2)
      rw [val u (by omega)]
      have v := bmem hb.1 (t:=u) (by omega) (by omega)
      omega
    apply transport_step eq rp l t size pair bound
    intro x xl xu
    obtain ⟨i,iu,ix,ci,xi⟩ := lift x (by omega) (by omega)
    obtain ⟨k,ku,ky,ck,yk⟩ := lift (x+r) (by omega) (by omega)
    rw [val x (by omega),val (x+r) (by omega)]
    exact linear_step (x:=x+A) nz xi yk (lower i k iu ku (by omega))
      (line x xl (by omega)) (by rw [show x+A+r = x+r+A by omega]; exact line (x+r) (by omega) xu)

/-- Choose a period at most the number of omitted sites. On the
affine strip the step holds as an equality of integers. -/
theorem short_period {m : ℕ} {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {L T A : ℕ} (l : 1 ≤ L) (t : 1 ≤ T) (wide : 5 ≤ L+T) (size : L+T ≤ 2^m)
    (line : ∀ i, L ≤ i → i+T ≤ 2^m → b i%3=(i+A)%3) :
    ∃ j : ℕ, 2 ≤ j ∧ j < m ∧ 2^j < L+T ∧ L+T ≤ 2*2^j ∧ b (2^j)=2^j ∧
      (∀ i, 1 ≤ i → i+2^j < 2^m → b (i+2^j) ≡ b i+2^j [MOD 2^m]) ∧
      ∀ i, L ≤ i → i+2^j+T ≤ 2^m → b (i+2^j) = b i+2^j := by
  obtain ⟨j,hj,lo,hi⟩ := power_before (u:=L+T-1) (by omega)
  have jm : j < m := by
    by_contra bad
    have impossible := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ j by omega)
    omega
  have pos : 0 < 2^j := Nat.pow_pos (by decide)
  have np : ¬ 3 ∣ 2^m :=
    fun bad => (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
  have step := affine_period (by omega : 1 ≤ j) jm hb (r:=2^j) rfl l t (by omega) line
  have row (i : ℕ) (il : 1 ≤ i) (iu : i+2^j < 2^m) :
      b (i+2^j) = b i+2^j ∨ b (i+2^j)+2^m = b i+2^j := by
    have a := step i (i+2^j) (by omega) iu (Or.inl rfl)
    simpa only [if_neg (show i ≠ 0 by omega),if_neg (show i+2^j ≠ 0 by omega)] using a
  refine ⟨j,hj,jm,by omega,by omega,?_,?_,?_⟩
  · have a := step 0 (2^j) (by omega) (by omega) (Or.inl (zero_add _).symm)
    simp only [if_neg (show 2^j ≠ 0 by omega), if_true,zero_add] at a
    omega
  · intro i il iu
    rcases row i il iu with e|e
    · rw [e]
    · unfold Nat.ModEq
      rw [← e,Nat.add_mod_right]
  · intro i il iu
    have x := line i il (by omega)
    have y := line (i+2^j) (by omega) iu
    rcases row i (by omega) (by omega) with e|e <;> omega

/-- In the oriented side case a nonempty left flank is shifted by q,
whereas the right flank agrees with the indices. -/
theorem profile_side {m : ℕ} (hm : 5 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {l u : ℕ} (sl : 2 ≤ l) (width : l+14 ≤ u) (su : u < 2^(m-1))
    (right : ∀ i, u < i → i ≤ 2^m-2 → b i % 3 = i % 3)
    (seg : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ l ≤ i ∧ i ≤ u)) :
    5*l+10 ≤ 2*u ∧
    (∀ i, 2 ≤ i → i ≤ l+1 → 3 ≤ l → b i%3=(i+2^m)%3) ∧
    ∃ j : ℕ, 2 ≤ j ∧ j < m ∧ 2^j ≤ u+2 ∧ u+2 < 2*2^j ∧ b (2^j)=2^j ∧
      (∀ i, 1 ≤ i → i+2^j < 2^m → b (i+2^j) ≡ b i+2^j [MOD 2^m]) ∧
      ∀ i, u < i → i+2^j ≤ 2^m-2 → b (i+2^j) = b i+2^j := by
  have hn : 2^m = 2*2^(m-1) := pow_succ_pred (by omega)
  obtain ⟨j,hj,jm,jl,ju,root,step,strip⟩ :=
    short_period hb (L:=u+1) (T:=2) (A:=0) (by omega) (by decide) (by omega) (by omega)
      (fun i a c => right i a (by omega))
  refine And.intro ?_ (And.intro ?_ ⟨j,hj,jm,by omega,by omega,root,step,
    fun i a c => strip i a (by omega)⟩)
  all_goals
    rcases sl.eq_or_lt with near|far
    · omega
    have left (i : ℕ) (a : 2 ≤ i) (c : i < l) : 3 ∣ b i + b (i+1) + b (i+2) := by
      by_contra bad
      have z := (seg i a (by omega)).mp bad
      omega
    obtain ⟨fst,v,_,_,vu,vv⟩ := side_profile hm hb (by omega) (by omega) su left right
      (fun i a c => (seg i (by omega) (by omega)).mpr ⟨a,c⟩)
    first | exact fun i a c _ => fst i a c | omega

/-- For a short central interval the projection one level lower
has a period strictly smaller than the number of marked starts. -/
theorem profile_middle {m : ℕ} (hm : 5 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ k, 1 ≤ k → k < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^k] → b s ≡ b t [MOD 2^k])
    {p R S : ℕ} (ep : p = 2^(m-1)) (lo : 12 ≤ R+S) (hi : R+S+3 ≤ 2^(m-1-1))
    (_side : S ≤ R)
    (flat : ∀ i, R < i → i+S < p → i ≤ p-2 → b i%p%3=i%3) :
    ∃ j : ℕ, 2 ≤ j ∧ j < m-1 ∧ 2^j < R+S+3 ∧ R+S+3 ≤ 2*2^j ∧ b (2^j)%p=2^j ∧
      ∀ i, 1 ≤ i → i+2^j < p → b (i+2^j) ≡ b i+2^j [MOD p] := by
  subst p
  have hp : 2^(m-1) = 2*2^(m-1-1) := pow_succ_pred (by omega)
  have c := isIso_bar (by omega : 2 ≤ m) hb
  obtain ⟨j,hj,jm,jl,ju,root,step,_⟩ :=
    short_period c (L:=R+1) (T:=S+2) (A:=0) (by omega) (by omega) (by omega)
      (by omega) (fun i a d => flat i a (by omega) (by omega))
  refine ⟨j,hj,jm,by omega,by omega,root,?_⟩
  intro i l u
  have g := step i l u
  change b (i+2^j)%2^(m-1) ≡ b i%2^(m-1)+2^j [MOD 2^(m-1)] at g
  unfold Nat.ModEq at g ⊢
  rwa [Nat.mod_mod, Nat.mod_add_mod] at g

/-- A run strictly to one side. The right flank fixes the sign,
and the displacement has a dyadic period controlled by the last mark. -/
def H1 : Prop :=
  ∀ m : ℕ, 6 ≤ m → ∀ a : ℕ → ℕ,
    Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) →
    (∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
       s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j]) →
    (∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i) →
    let q := 2^(m-1)
    let b := fun i => a i % q
    let p := 2^(m-1-1)
    ∀ l u : ℕ, 2 ≤ l → l+14 ≤ u → u < p → 5*l+10 ≤ 2*u →
      (∀ i, 2 ≤ i → i ≤ l+1 → 3 ≤ l → b i%3=(i+q)%3) →
      (∀ i, u < i → i ≤ q-2 → b i%3=i%3) →
      (∃ j : ℕ, 2 ≤ j ∧ j < m-1 ∧ 2^j ≤ u+2 ∧ u+2 < 2*2^j ∧ b (2^j)=2^j ∧
        (∀ i, 1 ≤ i → i+2^j < q → b (i+2^j) ≡ b i+2^j [MOD q]) ∧
        ∀ i, u < i → i+2^j ≤ q-2 → b (i+2^j) = b i+2^j) →
      (∀ i, l ≤ i → i ≤ u → ¬ 3 ∣ b i + b (i+1) + b (i+2)) → False

/-- A central run of at most q/4 starts, written [p-2-S,p+R].
Here the period one level down is shorter than the run. -/
def H2 : Prop :=
  ∀ m : ℕ, 6 ≤ m → ∀ a : ℕ → ℕ,
    Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) →
    (∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
       s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j]) →
    (∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i) →
    let q := 2^(m-1)
    let b := fun i => a i % q
    let p := 2^(m-1-1)
    ∀ R S : ℕ, S ≤ R → 12 ≤ R+S → R+S+3 ≤ 2^(m-1-1-1) →
      (∀ i, 2 ≤ i → i+S < p → b i%3=(i+p)%3) →
      (∀ i, R < i → i ≤ p-2 → b (i+p)%3=i%3) →
      (∃ j : ℕ, 2 ≤ j ∧ j < m-1-1 ∧ 2^j < R+S+3 ∧ R+S+3 ≤ 2*2^j ∧ b (2^j)%p=2^j ∧
        ∀ i, 1 ≤ i → i+2^j < p → b (i+2^j) ≡ b i+2^j [MOD p]) →
      (∀ i, p-2 ≤ i+S → i ≤ p+R → ¬ 3 ∣ b i + b (i+1) + b (i+2)) → False

/-- A central run longer than q/4, oriented to extend at least
as far to the right as to the left. -/
def H3 : Prop :=
  ∀ m : ℕ, 6 ≤ m → ∀ a : ℕ → ℕ,
    Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) →
    (∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
       s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j]) →
    (∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i) →
    let q := 2^(m-1)
    let b := fun i => a i % q
    let p := 2^(m-1-1)
    ∀ l u : ℕ, 3 ≤ l → l+2 ≤ p → p ≤ u → q-2 ≤ l+u →
      u+2 ≤ q-2 → l+14 ≤ u → 2^(m-1-1-1) < u+1-l →
      (∀ i, 2 ≤ i → i+2 ≤ q-2 →
        ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ l ≤ i ∧ i ≤ u)) → False

theorem complement_run {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q l u : ℕ} (eq : q=2^(m-1))
    (seg : ∀ i, 2 ≤ i → i+2 ≤ q-2 →
      ((¬ 3 ∣ a i%q + a (i+1)%q + a (i+2)%q) ↔ l ≤ i ∧ i ≤ u)) :
    ∃ f : ℕ → ℕ, (Set.BijOn f (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → f s ≡ f t [MOD 2^j]) ∧
      (∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, f i) ∧
      (∀ t, 1 ≤ t → t < q → f t % q = q-a t%q) ∧
      ∀ i, 2 ≤ i → i+2 ≤ q-2 →
        ((¬ 3 ∣ f i%q + f (i+1)%q + f (i+2)%q) ↔ l ≤ i ∧ i ≤ u) := by
  obtain ⟨f,hf,hB,val⟩ := lift_symmetry (by omega) ha h eq (c:=fun t => q-a t%q)
    (Or.inr (Or.inl rfl))
  refine ⟨f,hf,hB,val,?_⟩
  intro i il iu
  rw [val i (by omega) (by omega),val (i+1) (by omega) (by omega),val (i+2) (by omega) (by omega)]
  subst q
  have hb := isIso_bar (by omega : 2 ≤ m) ha
  exact (not_congr (complement_triple hb.1 il iu)).trans (seg i il iu)

theorem side_finish (h₁ : OMA.R_good_permutations_composite_mersenne_R1_H3_R1_H1_R1_H2_R1.H1) {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q l u : ℕ} (eq : q=2^(m-1)) (sl : 2 ≤ l) (width : l+14 ≤ u)
    (su : u+2 ≤ q-2) (side : u < 2^(m-1-1))
    (seg : ∀ i, 2 ≤ i → i+2 ≤ q-2 →
      ((¬ 3 ∣ a i%q + a (i+1)%q + a (i+2)%q) ↔ l ≤ i ∧ i ≤ u))
    (right : ∀ i, u < i → i ≤ q-2 → a i%q%3=i%3) : False := by
  subst q
  have hb := isIso_bar (by omega : 2 ≤ m) ha
  obtain ⟨sm,left,period⟩ := profile_side (by omega) hb sl width side right seg
  exact h₁ m hm a ha.1 ha.2 h l u sl width side sm left right period
    (fun i li ui => (seg i (by omega) (by omega)).mpr ⟨li,ui⟩)

theorem center_finish (h₂ : OMA.R_good_permutations_composite_mersenne_R1_H3_R1_H1_R1_H2_R1.H2) {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q p l u R S : ℕ} (eq : q=2^(m-1)) (ep : p=2^(m-1-1))
    (sl : 2 ≤ l) (su : u+2 ≤ q-2) (el : l+S+2=p) (eu : u=p+R)
    (side : S ≤ R) (lo : 12 ≤ R+S) (hi : R+S+3 ≤ 2^(m-1-1-1))
    (seg : ∀ i, 2 ≤ i → i+2 ≤ q-2 →
      ((¬ 3 ∣ a i%q + a (i+1)%q + a (i+2)%q) ↔ l ≤ i ∧ i ≤ u))
    (flat : ∀ i, R < i → i+S < p → i ≤ p-2 → a i%q%p%3=i%3) : False := by
  subst q
  have hb := isIso_bar (by omega : 2 ≤ m) ha
  obtain ⟨left,right⟩ := bent_flanks (by omega) hb (R:=R) (S:=S) ep (by omega) hi
    (fun i a c => (seg i a (by omega)).trans (by omega)) flat
  have period := profile_middle (by omega) hb ep lo hi side flat
  subst p
  exact h₂ m hm a ha.1 ha.2 h R S side lo hi left right period
    (fun i li ui => (seg i (by omega) (by omega)).mpr ⟨by omega,by omega⟩)

/-- The left endpoint can be 2 after reversal. A proper central
interval in this orientation still has a nonempty left flank. -/
theorem oriented_run (h₁ : OMA.R_good_permutations_composite_mersenne_R1_H3_R1_H1_R1_H2_R1.H1) (h₂ : OMA.R_good_permutations_composite_mersenne_R1_H3_R1_H1_R1_H2_R1.H2) (h₃ : OMA.R_good_permutations_composite_mersenne_R1_H3_R1_H1_R1_H2_R1.H3)
    {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q p l u : ℕ} (eq : q=2^(m-1)) (ep : p=2^(m-1-1))
    (sl : 2 ≤ l) (width : l+14 ≤ u) (su : u+2 ≤ q-2)
    (proper : 3 ≤ l ∨ u+2 < q-2)
    (pos : u < p ∨ (l+2 ≤ p ∧ p ≤ u ∧ q-2 ≤ l+u))
    (seg : ∀ i, 2 ≤ i → i+2 ≤ q-2 →
      ((¬ 3 ∣ a i%q + a (i+1)%q + a (i+2)%q) ↔ l ≤ i ∧ i ≤ u)) : False := by
  subst q
  have hb := isIso_bar (by omega : 2 ≤ m) ha
  have hq : 2^(m-1) = 2*p := ep ▸ pow_succ_pred (m:=m-1) (by omega)
  rcases pos with side|⟨lp,pu,orient⟩
  · have clean (i : ℕ) (il : u+1 ≤ i) (iu : i+2 ≤ 2^(m-1)-2) :
        3 ∣ a i%2^(m-1)+a (i+1)%2^(m-1)+a (i+2)%2^(m-1) := by
      by_contra bad
      have z := (seg i (by omega) iu).mp bad
      omega
    rcases right_flank (by omega) hb ep (by omega) side clean with line|line
    · exact side_finish h₁ hm ha h rfl sl width su (by omega) seg line
    obtain ⟨f,hf,hB,val,seg'⟩ := complement_run hm ha h rfl seg
    refine side_finish h₁ hm hf hB rfl sl width su (by omega) seg' ?_
    intro i il iu
    rw [val i (by omega) (by omega)]
    exact line i il iu
  by_cases big : 2^(m-1-1-1) < u+1-l
  · subst p
    exact h₃ m hm a ha.1 ha.2 h l u (by omega) lp pu orient su width big seg
  let R := u-p
  let S := p-2-l
  have hi : R+S+3 ≤ 2^(m-1-1-1) := by omega
  rcases center_sign (by omega) hb ep (R:=R) (S:=S) (by omega) hi
    (fun i il iu => (seg i il (by omega)).trans (by omega)) with line|line
  · exact center_finish h₂ hm ha h rfl ep sl su (by omega) (by omega)
      (by omega) (by omega) hi seg line
  obtain ⟨f,hf,hB,val,seg'⟩ := complement_run hm ha h rfl seg
  refine center_finish h₂ hm hf hB rfl ep sl su (R:=R) (S:=S) (by omega) (by omega)
    (by omega) (by omega) hi seg' ?_
  intro i il iu top
  rw [val i (by omega) (by omega)]
  exact line i il iu top

theorem main : H1 → H2 → H3 → OMA.R_good_permutations_composite_mersenne_R1_H3_R1_H1_R1.H2 := by
  intro h₁ h₂ h₃ m hm a bij iso h
  dsimp only
  intro _ l u sl width su _ low left right
  have ha := And.intro bij iso
  let q := 2^(m-1)
  let p := 2^(m-1-1)
  have hq : q = 2*p := pow_succ_pred (by omega)
  have seg (i : ℕ) (il : 2 ≤ i) (iu : i+2 ≤ q-2) :
      ((¬ 3 ∣ a i%q + a (i+1)%q + a (i+2)%q) ↔ l ≤ i ∧ i ≤ u) := by
    constructor
    · intro bad
      exact ⟨le_of_not_gt (fun z => bad (left i il z)),
        le_of_not_gt (fun z => bad (right i z iu))⟩
    rintro ⟨li,ui⟩
    apply (paired_window (by omega) ha h rfl il iu).mpr
    rw [Nat.div_eq_of_lt (low i li (by omega)),
        Nat.div_eq_of_lt (low (i+1) (by omega) (by omega)),
        Nat.div_eq_of_lt (low (i+2) (by omega) (by omega))]
    exact ⟨rfl,rfl⟩
  have wide := length_fifteen hm ha h rfl (by omega) width su seg
  by_cases pos : u < p ∨ (l+2 ≤ p ∧ p ≤ u ∧ q-2 ≤ l+u)
  · exact oriented_run h₁ h₂ h₃ hm ha h rfl rfl (by omega) wide su (Or.inl sl) pos seg
  obtain ⟨f,hf,hB,val⟩ := lift_symmetry (by omega) ha h (q:=q) rfl (c:=fun t => a (q-t)%q)
    (Or.inr (Or.inr (Or.inl rfl)))
  refine oriented_run h₁ h₂ h₃ hm hf hB (q:=q) (p:=p) (l:=q-u-2) (u:=q-l-2)
    rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  intro i il iu
  have e := seg (q-i-2) (by omega) (by omega)
  rw [show q-i-2+1=q-(i+1) by omega,show q-i-2+2=q-i by omega] at e
  rw [val i (by omega) (by omega),val (i+1) (by omega) (by omega),val (i+2) (by omega) (by omega)]
  rw [show q-(i+2)=q-i-2 by omega]
  rw [show a (q-i)%q + a (q-(i+1))%q + a (q-i-2)%q =
          a (q-i-2)%q + a (q-(i+1))%q + a (q-i)%q by omega]
  exact e.trans (by omega)

end OMA.R_good_permutations_composite_mersenne_R1_H3_R1_H1_R1_H2_R1
