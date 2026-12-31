import OMAReductions.R_mse_2148523_R3
/- Adapted from Siddhartha Mahajan, suranyi-lean (4bed305b), Apache-2.0.
   https://github.com/Siddhartha-Mahajan/suranyi-lean
   Modified for Mathlib on Lean 4.33.1 and the consecutive product statement. -/
namespace SuranyiSieve

def modPowTR (b e m : ℕ) : ℕ :=
  ((b ^ 256 % m) ^ (e / 256) * b ^ (e % 256)) % m

def checkPrimesTR (c fac : Nat) : List Nat → Bool
  | [] => true
  | p :: ps =>
    if modPowTR ((c * (fac % p) + 1) % p) ((p - 1) / 2) p == p - 1 then false
    else checkPrimesTR c fac ps

def eulerPassTR (c M : Nat) (ps : List Nat) : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | steps + 1, a, fac, acc =>
    let fac' := (fac * a) % M
    let acc' := if checkPrimesTR c fac' ps then a :: acc else acc
    eulerPassTR c M ps steps (a + 1) fac' acc'

def filterSortedTR (c M : Nat) (ps : List Nat) :
    Nat → Nat → Nat → List Nat → List Nat → List Nat
  | 0, _, _, _, acc => acc.reverse
  | _, _, _, [], acc => acc.reverse
  | steps + 1, a, fac, t :: ts, acc =>
    let fac' := (fac * a) % M
    if a == t then
      let acc' := if checkPrimesTR c fac' ps then a :: acc else acc
      filterSortedTR c M ps steps (a + 1) fac' ts acc'
    else
      filterSortedTR c M ps steps (a + 1) fac' (t :: ts) acc

def stagedEuler (c : Nat) : List (Nat × List Nat) → Nat → List Nat
  | [], _ => []
  | (M, ps) :: rest, steps =>
    let s1 := eulerPassTR c M ps steps 2 1 []
    rest.foldl (fun targets (Mi, psi) => filterSortedTR c Mi psi steps 2 1 targets []) s1

end SuranyiSieve

namespace SuranyiSieve

def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | f + 1, b, e, m =>
    if e == 0 then 1
    else
      let h := modPowAux f ((b * b) % m) (e / 2) m
      if e % 2 == 1 then (b * h) % m else h

lemma modPowAux_eq : ∀ (f b e m : ℕ), 1 < m → e < 2 ^ f →
    modPowAux f b e m = (b ^ e) % m
  | 0, b, e, m, hm, he => by
    have he0 : e = 0 := by simpa using he
    subst he0; simp [modPowAux, Nat.mod_eq_of_lt hm]
  | f + 1, b, e, m, hm, he => by
    unfold modPowAux
    by_cases he0 : e = 0
    · subst he0; simp [Nat.mod_eq_of_lt hm]
    · simp only [beq_iff_eq, he0, ↓reduceIte]
      have he_half : e / 2 < 2 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        simpa [pow_succ] using he
      have ih := modPowAux_eq f ((b * b) % m) (e / 2) m hm he_half
      rw [ih]
      have hsq : ((b * b) % m) ^ (e / 2) % m = (b ^ (2 * (e / 2))) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul, mul_comm]
      split_ifs with hodd
      · have hmod : e % 2 = 1 := by simpa using hodd
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        rw [Nat.mul_mod, hsq, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', ← hdecomp]
      · have hmod : e % 2 = 0 := by
          have : e % 2 ≠ 1 := by simpa using hodd
          omega
        have hdecomp : e = 2 * (e / 2) := by omega
        rw [hsq, ← hdecomp]

lemma euler_non_square {p r x : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hmod : modPowAux 19 (r % p) ((p - 1) / 2) p = p - 1) (hp_lt : p < 2 ^ 20) :
    r % p ≠ (x * x) % p := by
  intro heq
  have hm : 1 < p := hp.one_lt
  have hexp : (p - 1) / 2 < 2 ^ 19 := by omega
  rw [modPowAux_eq 19 (r % p) ((p - 1) / 2) p hm hexp, Nat.pow_mod, heq, ← Nat.pow_mod] at hmod
  rw [← Nat.pow_mod] at hmod
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have hcast : (((x * x) ^ ((p - 1) / 2) : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
    rw [← ZMod.natCast_mod, hmod]
  have h2 : 2 * ((p - 1) / 2) = p - 1 := by
    have hodd := hp.eq_two_or_odd.resolve_left hp2
    omega
  have hpow : (x : ZMod p) ^ (p - 1) = (-1 : ZMod p) := by
    calc (x : ZMod p) ^ (p - 1)
        = (x : ZMod p) ^ (2 * ((p - 1) / 2)) := by rw [h2]
      _ = ((x * x : ℕ) : ZMod p) ^ ((p - 1) / 2) := by push_cast; ring
      _ = (((x * x) ^ ((p - 1) / 2) : ℕ) : ZMod p) := by push_cast; rfl
      _ = ((p - 1 : ℕ) : ZMod p) := hcast
      _ = -1 := by
          rw [Nat.cast_sub hp.pos, Nat.cast_one, ZMod.natCast_self, zero_sub]
  have hx0 : (x : ZMod p) ≠ 0 := by
    intro hx
    rw [hx, zero_pow (by omega)] at hpow
    have h10 : (1 : ZMod p) = 0 := by linear_combination hpow
    exact one_ne_zero h10
  have hflt : (x : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  rw [hflt] at hpow
  have h20 : (2 : ZMod p) = 0 := by linear_combination hpow
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

def eulerPass (c M : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc.reverse
  | steps + 1, a, fac, acc =>
    let fac' := (fac * a) % M
    let ok := ps.all fun p =>
      modPowAux 19 ((c * (fac' % p) + 1) % p) ((p - 1) / 2) p != p - 1
    let acc' := if ok then a :: acc else acc
    eulerPass c M ps steps (a + 1) fac' acc'

def filterSorted (c M : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _, _, acc => acc.reverse
  | _, _, _, [], acc => acc.reverse
  | steps + 1, a, fac, t :: ts, acc =>
    let fac' := (fac * a) % M
    if a == t then
      let ok := ps.all fun p =>
        modPowAux 19 ((c * (fac' % p) + 1) % p) ((p - 1) / 2) p != p - 1
      let acc' := if ok then a :: acc else acc
      filterSorted c M ps steps (a + 1) fac' ts acc'
    else
      filterSorted c M ps steps (a + 1) fac' (t :: ts) acc

lemma mem_eulerPass_acc (c M : ℕ) (ps : List ℕ) :
    ∀ (steps a fac : ℕ) (acc : List ℕ) (A : ℕ),
      A ∈ acc → A ∈ eulerPass c M ps steps a fac acc
  | 0, _, _, acc, A, h => by simpa [eulerPass] using h
  | steps + 1, a, fac, acc, A, h => by
    simp only [eulerPass]
    split_ifs
    · exact mem_eulerPass_acc c M ps steps (a + 1) _ (a :: acc) A (List.mem_cons_of_mem _ h)
    · exact mem_eulerPass_acc c M ps steps (a + 1) _ acc A h

lemma eulerPass_pairwise (c M : ℕ) (ps : List ℕ) :
    ∀ (steps a fac : ℕ) (acc : List ℕ),
      acc.Pairwise (· > ·) → (∀ x ∈ acc, x < a) →
      (eulerPass c M ps steps a fac acc).Pairwise (· < ·)
  | 0, _, _, acc, hacc, _ => by simpa [eulerPass, List.pairwise_reverse] using hacc
  | steps + 1, a, fac, acc, hacc, hlt => by
    simp only [eulerPass]
    split_ifs
    · refine eulerPass_pairwise c M ps steps (a + 1) _ (a :: acc) ?_ ?_
      · exact List.pairwise_cons.mpr ⟨fun x hx => hlt x hx, hacc⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact lt_trans (hlt x hx') (by omega)
    · exact eulerPass_pairwise c M ps steps (a + 1) _ acc hacc (fun x hx => lt_trans (hlt x hx) (by omega))

lemma eulerPass_ge (c M : ℕ) (ps : List ℕ) :
    ∀ (steps a fac : ℕ) (acc : List ℕ) (x : ℕ),
      2 ≤ a → (∀ y ∈ acc, 2 ≤ y) →
      x ∈ eulerPass c M ps steps a fac acc → 2 ≤ x
  | 0, _, _, acc, x, _, hacc, hx => by
    simp only [eulerPass, List.mem_reverse] at hx; exact hacc x hx
  | steps + 1, a, fac, acc, x, ha, hacc, hx => by
    simp only [eulerPass] at hx
    split_ifs at hx
    · exact eulerPass_ge c M ps steps (a + 1) _ (a :: acc) x (by omega)
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy' <;> [exact ha; exact hacc y hy']) hx
    · exact eulerPass_ge c M ps steps (a + 1) _ acc x (by omega) hacc hx

lemma eulerPass_mem (c M : ℕ) (ps : List ℕ) (hM : 1 < M)
    (hdiv : ∀ p ∈ ps, p ∣ M) (hprime : ∀ p ∈ ps, Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20) :
    ∀ (steps a fac : ℕ) (acc : List ℕ) (A x : ℕ),
      2 ≤ a → fac = (a - 1).factorial % M →
      a ≤ A → A < a + steps → c * A.factorial + 1 = x * x →
      A ∈ eulerPass c M ps steps a fac acc
  | 0, a, _, _, A, _, _, _, hge, hlt, _ => by omega
  | steps + 1, a, fac, acc, A, x, ha, hfac, hge, hlt, hsq => by
    simp only [eulerPass]
    have hfac' : (fac * a) % M = a.factorial % M := by
      rw [hfac, Nat.mod_mul_mod, mul_comm, Nat.mul_factorial_pred (by omega : a ≠ 0)]
    by_cases hAa : A = a
    · subst hAa
      have hok : (ps.all fun p =>
          modPowAux 19 ((c * ((fac * A % M) % p) + 1) % p) ((p - 1) / 2) p != p - 1) = true := by
        rw [List.all_eq_true]
        intro p hp
        obtain ⟨hpr, hp2, hplt⟩ := hprime p hp
        have hmodp : (fac * A % M) % p = A.factorial % p := by
          rw [hfac', Nat.mod_mod_of_dvd _ (hdiv p hp)]
        have hcr : (c * (A.factorial % p) + 1) % p = (c * A.factorial + 1) % p := by
          simp [Nat.add_mod, Nat.mul_mod]
        rw [hmodp, hcr]
        simp only [bne_iff_ne, ne_eq]
        intro heq
        have hns := euler_non_square hpr hp2 heq hplt (x := x)
        rw [hsq] at hns
        exact hns rfl
      rw [hok]
      simp only [ite_true]
      exact mem_eulerPass_acc c M ps steps (A + 1) _ (A :: acc) A (by simp)
    · split_ifs
      · exact eulerPass_mem c M ps hM hdiv hprime steps (a + 1) (fac * a % M) (a :: acc) A x
          (by omega) (by simpa [Nat.add_sub_cancel] using hfac') (by omega) (by omega) hsq
      · exact eulerPass_mem c M ps hM hdiv hprime steps (a + 1) (fac * a % M) acc A x
          (by omega) (by simpa [Nat.add_sub_cancel] using hfac') (by omega) (by omega) hsq

lemma mem_filterSorted_acc (c M : ℕ) (ps : List ℕ) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ) (A : ℕ),
      A ∈ acc → A ∈ filterSorted c M ps steps a fac targets acc
  | 0, _, _, _, acc, A, h => by simpa [filterSorted] using h
  | _ + 1, _, _, [], acc, A, h => by simpa [filterSorted] using h
  | steps + 1, a, fac, t :: ts, acc, A, h => by
    simp only [filterSorted]
    split_ifs
    · exact mem_filterSorted_acc c M ps steps (a + 1) _ ts (a :: acc) A (List.mem_cons_of_mem _ h)
    · exact mem_filterSorted_acc c M ps steps (a + 1) _ ts acc A h
    · exact mem_filterSorted_acc c M ps steps (a + 1) _ (t :: ts) acc A h

lemma filterSorted_mem (c M : ℕ) (ps : List ℕ) (hM : 1 < M)
    (hdiv : ∀ p ∈ ps, p ∣ M) (hprime : ∀ p ∈ ps, Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ) (A x : ℕ),
      2 ≤ a → fac = (a - 1).factorial % M →
      targets.Pairwise (· < ·) → (∀ y ∈ targets, a ≤ y) →
      A ∈ targets → A < a + steps → c * A.factorial + 1 = x * x →
      A ∈ filterSorted c M ps steps a fac targets acc
  | 0, a, _, targets, acc, A, _, _, _, _, hge, hmem, hlt, _ => by
    have := hge A hmem; omega
  | steps + 1, a, fac, [], acc, A, _, _, _, _, _, hmem, _, _ => by simp at hmem
  | steps + 1, a, fac, t :: ts, acc, A, x, ha, hfac, ht, hge, hmem, hlt, hsq => by
    simp only [filterSorted]
    have hts : ts.Pairwise (· < ·) := (List.pairwise_cons.mp ht).2
    have ht_lt : ∀ y ∈ ts, t < y := (List.pairwise_cons.mp ht).1
    have hfac' : (fac * a) % M = a.factorial % M := by
      rw [hfac, Nat.mod_mul_mod, mul_comm, Nat.mul_factorial_pred (by omega : a ≠ 0)]
    by_cases hat : a = t
    · have hbeq : (a == t) = true := by simpa using hat
      simp only [hbeq, ↓reduceIte]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hok : (ps.all fun p =>
            modPowAux 19 ((c * ((fac * a % M) % p) + 1) % p) ((p - 1) / 2) p != p - 1) = true := by
          rw [List.all_eq_true]
          intro p hp
          obtain ⟨hpr, hp2, hplt⟩ := hprime p hp
          have hmodp : (fac * a % M) % p = a.factorial % p := by
            rw [hfac', Nat.mod_mod_of_dvd _ (hdiv p hp)]
          have hcr : (c * (a.factorial % p) + 1) % p = (c * a.factorial + 1) % p := by
            simp [Nat.add_mod, Nat.mul_mod]
          rw [hmodp, hcr]
          simp only [bne_iff_ne, ne_eq]
          intro heq
          have hns := euler_non_square hpr hp2 heq hplt (x := x)
          rw [hat, hsq] at hns
          exact hns rfl
        rw [hok, ← hat]
        simp only [ite_true]
        exact mem_filterSorted_acc c M ps steps (a + 1) _ ts (a :: acc) a (by simp)
      · split_ifs
        · exact filterSorted_mem c M ps hM hdiv hprime steps (a + 1) (fac * a % M) ts (a :: acc) A x
            (by omega) (by simpa [Nat.add_sub_cancel] using hfac') hts
            (fun y hy => by have := ht_lt y hy; omega) hmem' (by omega) hsq
        · exact filterSorted_mem c M ps hM hdiv hprime steps (a + 1) (fac * a % M) ts acc A x
            (by omega) (by simpa [Nat.add_sub_cancel] using hfac') hts
            (fun y hy => by have := ht_lt y hy; omega) hmem' (by omega) hsq
    · have hbeq : (a == t) = false := beq_false_of_ne hat
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hge' : ∀ y ∈ t :: ts, a + 1 ≤ y := by
        intro y hy
        have hta : t ≥ a := hge t (by simp)
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · have := ht_lt y hy'; omega
      exact filterSorted_mem c M ps hM hdiv hprime steps (a + 1) (fac * a % M) (t :: ts) acc A x
        (by omega) (by simpa [Nat.add_sub_cancel] using hfac') ht hge' hmem (by omega) hsq

lemma filterSorted_pairwise (c M : ℕ) (ps : List ℕ) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ),
      targets.Pairwise (· < ·) → acc.Pairwise (· > ·) →
      (∀ x ∈ acc, ∀ y ∈ targets, x < y) →
      (∀ y ∈ targets, a ≤ y) →
      (filterSorted c M ps steps a fac targets acc).Pairwise (· < ·)
  | 0, _, _, _, acc, _, hacc, _, _ => by
    simpa [filterSorted, List.pairwise_reverse] using hacc
  | _ + 1, _, _, [], acc, _, hacc, _, _ => by
    simpa [filterSorted, List.pairwise_reverse] using hacc
  | steps + 1, a, fac, t :: ts, acc, ht, hacc, hlt, hge => by
    simp only [filterSorted]
    have hts : ts.Pairwise (· < ·) := (List.pairwise_cons.mp ht).2
    have ht_lt : ∀ y ∈ ts, t < y := (List.pairwise_cons.mp ht).1
    split_ifs with ha hok
    · have ha_eq : a = t := by simpa using ha
      subst ha_eq
      refine filterSorted_pairwise c M ps steps (a + 1) _ ts (a :: acc) hts ?_ ?_ ?_
      · exact List.pairwise_cons.mpr ⟨fun x hx => hlt x hx a (by simp), hacc⟩
      · intro x hx y hy
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ht_lt y hy
        · exact hlt x hx' y (List.mem_cons_of_mem _ hy)
      · intro y hy; have := ht_lt y hy; omega
    · have ha_eq : a = t := by simpa using ha
      exact filterSorted_pairwise c M ps steps (a + 1) _ ts acc hts hacc
        (fun x hx y hy => hlt x hx y (List.mem_cons_of_mem _ hy))
        (fun y hy => by have := ht_lt y hy; omega)
    · have hne : a ≠ t := by simpa using ha
      have hta : a < t := by have := hge t (by simp); omega
      exact filterSorted_pairwise c M ps steps (a + 1) _ (t :: ts) acc ht hacc hlt
        (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · omega
          · have := ht_lt y hy'; omega)

lemma filterSorted_ge (c M : ℕ) (ps : List ℕ) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ) (x : ℕ),
      2 ≤ a → (∀ y ∈ targets, 2 ≤ y) → (∀ y ∈ acc, 2 ≤ y) →
      x ∈ filterSorted c M ps steps a fac targets acc → 2 ≤ x
  | 0, _, _, _, acc, x, _, _, hacc, hx => by
    simp only [filterSorted, List.mem_reverse] at hx; exact hacc x hx
  | _ + 1, _, _, [], acc, x, _, _, hacc, hx => by
    simp only [filterSorted, List.mem_reverse] at hx; exact hacc x hx
  | steps + 1, a, fac, t :: ts, acc, x, ha, hts, hacc, hx => by
    simp only [filterSorted] at hx
    split_ifs at hx
    · exact filterSorted_ge c M ps steps (a + 1) _ ts (a :: acc) x (by omega)
        (fun y hy => hts y (by simp [hy]))
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy' <;> [exact ha; exact hacc y hy']) hx
    · exact filterSorted_ge c M ps steps (a + 1) _ ts acc x (by omega)
        (fun y hy => hts y (by simp [hy])) hacc hx
    · exact filterSorted_ge c M ps steps (a + 1) _ (t :: ts) acc x (by omega) hts hacc hx

lemma modPowTR_eq (b e m : ℕ) : modPowTR b e m = b ^ e % m := by
  unfold modPowTR
  have h : (b ^ 256 % m) ^ (e / 256) % m = b ^ (256 * (e / 256)) % m := by
    rw [← Nat.pow_mod, ← pow_mul]
  rw [Nat.mul_mod, h, ← Nat.mul_mod, ← pow_add, Nat.div_add_mod]

lemma checkPrimesTR_eq (c fac : ℕ) (ps : List ℕ) (hprime : ∀ p ∈ ps, 1 < p ∧ p < 2 ^ 20) :
    checkPrimesTR c fac ps =
      ps.all (fun p => modPowAux 19 ((c * (fac % p) + 1) % p) ((p - 1) / 2) p != p - 1) := by
  induction ps with
  | nil => simp [checkPrimesTR]
  | cons p ps ih =>
    have hp1 : 1 < p := (hprime p (by simp)).1
    have hp20 : p < 2 ^ 20 := (hprime p (by simp)).2
    have hexp19 : (p - 1) / 2 < 2 ^ 19 := by omega
    have hpow : modPowTR ((c * (fac % p) + 1) % p) ((p - 1) / 2) p =
        modPowAux 19 ((c * (fac % p) + 1) % p) ((p - 1) / 2) p := by
      rw [modPowTR_eq, modPowAux_eq 19 _ _ p hp1 hexp19]
    simp only [checkPrimesTR, List.all_cons, hpow]
    by_cases h : modPowAux 19 ((c * (fac % p) + 1) % p) ((p - 1) / 2) p = p - 1
    · simp [h]
    · simp [h, ih (fun q hq => hprime q (by simp [hq]))]

lemma eulerPassTR_eq (c M : ℕ) (ps : List ℕ) (hprime : ∀ p ∈ ps, 1 < p ∧ p < 2 ^ 20) :
    ∀ (steps a fac : ℕ) (acc : List ℕ),
      eulerPassTR c M ps steps a fac acc = eulerPass c M ps steps a fac acc
  | 0, _, _, _ => rfl
  | steps + 1, a, fac, acc => by
    simp only [eulerPassTR, eulerPass, checkPrimesTR_eq c _ ps hprime]
    split_ifs <;> exact eulerPassTR_eq c M ps hprime steps (a + 1) ((fac * a) % M) _

lemma filterSortedTR_eq (c M : ℕ) (ps : List ℕ) (hprime : ∀ p ∈ ps, 1 < p ∧ p < 2 ^ 20) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ),
      filterSortedTR c M ps steps a fac targets acc = filterSorted c M ps steps a fac targets acc
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, [], _ => rfl
  | steps + 1, a, fac, t :: ts, acc => by
    simp only [filterSortedTR, filterSorted, checkPrimesTR_eq c _ ps hprime]
    split_ifs <;> exact filterSortedTR_eq c M ps hprime steps (a + 1) ((fac * a) % M) _ _

lemma stagedEuler_mem (c : ℕ) (stages : List (ℕ × List ℕ)) (steps A x : ℕ)
    (hA2 : 2 ≤ A) (hAlt : A < 2 + steps) (hsq : c * A.factorial + 1 = x * x)
    (hne : stages ≠ [])
    (hstages : ∀ st ∈ stages, 1 < st.1 ∧ ∀ p ∈ st.2, p ∣ st.1 ∧ Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20) :
    A ∈ stagedEuler c stages steps := by
  cases stages with
  | nil => exact absurd rfl hne
  | cons st0 rest =>
    obtain ⟨M0, ps0⟩ := st0
    have h0 := hstages (M0, ps0) (by simp)
    have h0_pr : ∀ p ∈ ps0, 1 < p ∧ p < 2 ^ 20 := fun p hp => ⟨(h0.2 p hp).2.1.one_lt, (h0.2 p hp).2.2.2⟩
    have h0_div : ∀ p ∈ ps0, p ∣ M0 := fun p hp => (h0.2 p hp).1
    have h0_prm : ∀ p ∈ ps0, Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20 := fun p hp => (h0.2 p hp).2
    have hfold : ∀ (rs : List (ℕ × List ℕ)) (targets : List ℕ),
        (∀ st ∈ rs, 1 < st.1 ∧ ∀ p ∈ st.2, p ∣ st.1 ∧ Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20) →
        targets.Pairwise (· < ·) → (∀ y ∈ targets, 2 ≤ y) → A ∈ targets →
        A ∈ rs.foldl (fun t (Mi : ℕ × List ℕ) => filterSortedTR c Mi.1 Mi.2 steps 2 1 t []) targets := by
      intro rs
      induction rs with
      | nil => intro targets _ _ _ hmem; exact hmem
      | cons r rs' ih =>
        intro targets hrs hpw hge hmem
        obtain ⟨Mi, psi⟩ := r
        have hi := hrs (Mi, psi) (by simp)
        have hi_pr : ∀ p ∈ psi, 1 < p ∧ p < 2 ^ 20 := fun p hp => ⟨(hi.2 p hp).2.1.one_lt, (hi.2 p hp).2.2.2⟩
        have hi_div : ∀ p ∈ psi, p ∣ Mi := fun p hp => (hi.2 p hp).1
        have hi_prm : ∀ p ∈ psi, Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20 := fun p hp => (hi.2 p hp).2
        simp only [List.foldl_cons, filterSortedTR_eq c Mi psi hi_pr]
        refine ih _ (fun s hs => hrs s (by simp [hs])) ?_ ?_ ?_
        · exact filterSorted_pairwise c Mi psi steps 2 1 targets [] hpw List.Pairwise.nil
            (fun _ h => by simp at h) hge
        · intro y hy
          exact filterSorted_ge c Mi psi steps 2 1 targets [] y le_rfl hge (fun _ h => by simp at h) hy
        · exact filterSorted_mem c Mi psi hi.1 hi_div hi_prm steps 2 1 targets [] A x le_rfl
            (by simp [Nat.mod_eq_of_lt hi.1]) hpw hge hmem hAlt hsq
    simp only [stagedEuler, eulerPassTR_eq c M0 ps0 h0_pr]
    refine hfold rest _ (fun s hs => hstages s (by simp [hs])) ?_ ?_ ?_
    · exact eulerPass_pairwise c M0 ps0 steps 2 1 [] List.Pairwise.nil (fun _ h => by simp at h)
    · intro y hy
      exact eulerPass_ge c M0 ps0 steps 2 1 [] y le_rfl (fun _ h => by simp at h) hy
    · exact eulerPass_mem c M0 ps0 h0.1 h0_div h0_prm steps 2 1 [] A x le_rfl
        (by simp [Nat.mod_eq_of_lt h0.1]) hA2 hAlt hsq

end SuranyiSieve

namespace SuranyiSieve

def facModTR (M : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, a, acc => facModTR M n (a + 1) ((acc * a) % M)

def stagedEulerAt (c a steps : Nat) : List (Nat × List Nat × Nat) → List Nat
  | [] => []
  | (M, ps, f) :: rest =>
    rest.foldl (fun t st => filterSortedTR c st.1 st.2.1 steps a st.2.2 t [])
      (eulerPassTR c M ps steps a f [])

def advanceFacs (n a : Nat) (stages : List (Nat × List Nat × Nat)) :
    List (Nat × List Nat × Nat) :=
  stages.map fun st => (st.1, st.2.1, facModTR st.1 n a st.2.2)

def StagesOK (a : ℕ) (stages : List (ℕ × List ℕ × ℕ)) : Prop :=
  ∀ st ∈ stages, 1 < st.1 ∧ (∀ p ∈ st.2.1, p ∣ st.1 ∧ Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20) ∧
    st.2.2 = (a - 1).factorial % st.1

lemma facModTR_eq (M : ℕ) : ∀ (n a acc : ℕ), 1 ≤ a → acc = (a - 1).factorial % M →
    facModTR M n a acc = (a - 1 + n).factorial % M
  | 0, a, acc, _, h => by simpa [facModTR] using h
  | n + 1, a, acc, ha, h => by
    have hstep : (acc * a) % M = a.factorial % M := by
      rw [h, Nat.mod_mul_mod, mul_comm, Nat.mul_factorial_pred (by omega : a ≠ 0)]
    have ih := facModTR_eq M n (a + 1) ((acc * a) % M) (by omega)
      (by rw [hstep, Nat.add_sub_cancel])
    simp only [facModTR]
    rw [ih, show a + 1 - 1 + n = a - 1 + (n + 1) by omega]

lemma StagesOK.advance {a n : ℕ} {stages : List (ℕ × List ℕ × ℕ)} (ha : 1 ≤ a)
    (h : StagesOK a stages) : StagesOK (a + n) (advanceFacs n a stages) := by
  intro st hst
  simp only [advanceFacs, List.mem_map] at hst
  obtain ⟨s, hs, rfl⟩ := hst
  obtain ⟨h1, h2, h3⟩ := h s hs
  refine ⟨h1, h2, ?_⟩
  rw [facModTR_eq s.1 n a s.2.2 ha h3, show a - 1 + n = a + n - 1 by omega]

lemma eulerPass_ge_of (c M : ℕ) (ps : List ℕ) (b : ℕ) :
    ∀ (steps a fac : ℕ) (acc : List ℕ) (x : ℕ),
      b ≤ a → (∀ y ∈ acc, b ≤ y) →
      x ∈ eulerPass c M ps steps a fac acc → b ≤ x
  | 0, _, _, acc, x, _, hacc, hx => by
    simp only [eulerPass, List.mem_reverse] at hx; exact hacc x hx
  | steps + 1, a, fac, acc, x, ha, hacc, hx => by
    simp only [eulerPass] at hx
    split_ifs at hx
    · exact eulerPass_ge_of c M ps b steps (a + 1) _ (a :: acc) x (by omega)
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy' <;> [exact ha; exact hacc y hy']) hx
    · exact eulerPass_ge_of c M ps b steps (a + 1) _ acc x (by omega) hacc hx

lemma filterSorted_ge_of (c M : ℕ) (ps : List ℕ) (b : ℕ) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ) (x : ℕ),
      b ≤ a → (∀ y ∈ targets, b ≤ y) → (∀ y ∈ acc, b ≤ y) →
      x ∈ filterSorted c M ps steps a fac targets acc → b ≤ x
  | 0, _, _, _, acc, x, _, _, hacc, hx => by
    simp only [filterSorted, List.mem_reverse] at hx; exact hacc x hx
  | _ + 1, _, _, [], acc, x, _, _, hacc, hx => by
    simp only [filterSorted, List.mem_reverse] at hx; exact hacc x hx
  | steps + 1, a, fac, t :: ts, acc, x, ha, hts, hacc, hx => by
    simp only [filterSorted] at hx
    split_ifs at hx
    · exact filterSorted_ge_of c M ps b steps (a + 1) _ ts (a :: acc) x (by omega)
        (fun y hy => hts y (by simp [hy]))
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy' <;> [exact ha; exact hacc y hy']) hx
    · exact filterSorted_ge_of c M ps b steps (a + 1) _ ts acc x (by omega)
        (fun y hy => hts y (by simp [hy])) hacc hx
    · exact filterSorted_ge_of c M ps b steps (a + 1) _ (t :: ts) acc x (by omega) hts hacc hx

lemma stagedEulerAt_mem (c a steps : ℕ) (stages : List (ℕ × List ℕ × ℕ)) (A x : ℕ)
    (ha : 2 ≤ a) (hAa : a ≤ A) (hAlt : A < a + steps) (hsq : c * A.factorial + 1 = x * x)
    (hne : stages ≠ []) (hok : StagesOK a stages) :
    A ∈ stagedEulerAt c a steps stages := by
  cases stages with
  | nil => exact absurd rfl hne
  | cons st0 rest =>
    obtain ⟨M0, ps0, f0⟩ := st0
    obtain ⟨h0M, h0ps, h0f⟩ := hok (M0, ps0, f0) (by simp)
    have h0_pr : ∀ p ∈ ps0, 1 < p ∧ p < 2 ^ 20 :=
      fun p hp => ⟨(h0ps p hp).2.1.one_lt, (h0ps p hp).2.2.2⟩
    have h0_div : ∀ p ∈ ps0, p ∣ M0 := fun p hp => (h0ps p hp).1
    have h0_prm : ∀ p ∈ ps0, Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20 := fun p hp => (h0ps p hp).2
    have hfold : ∀ (rs : List (ℕ × List ℕ × ℕ)) (targets : List ℕ),
        (∀ st ∈ rs, st ∈ rest) →
        targets.Pairwise (· < ·) → (∀ y ∈ targets, a ≤ y) → A ∈ targets →
        A ∈ rs.foldl (fun t (st : ℕ × List ℕ × ℕ) =>
          filterSortedTR c st.1 st.2.1 steps a st.2.2 t []) targets := by
      intro rs
      induction rs with
      | nil => intro targets _ _ _ hmem; exact hmem
      | cons r rs' ih =>
        intro targets hrs hpw hge hmem
        obtain ⟨Mi, psi, fi⟩ := r
        obtain ⟨hiM, hips, hif⟩ := hok (Mi, psi, fi) (by simp [hrs (Mi, psi, fi) (by simp)])
        have hi_pr : ∀ p ∈ psi, 1 < p ∧ p < 2 ^ 20 :=
          fun p hp => ⟨(hips p hp).2.1.one_lt, (hips p hp).2.2.2⟩
        have hi_div : ∀ p ∈ psi, p ∣ Mi := fun p hp => (hips p hp).1
        have hi_prm : ∀ p ∈ psi, Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20 := fun p hp => (hips p hp).2
        simp only [List.foldl_cons, filterSortedTR_eq c Mi psi hi_pr]
        refine ih _ (fun s hs => hrs s (by simp [hs])) ?_ ?_ ?_
        · exact filterSorted_pairwise c Mi psi steps a fi targets [] hpw List.Pairwise.nil
            (fun _ h => by simp at h) hge
        · intro y hy
          exact filterSorted_ge_of c Mi psi a steps a fi targets [] y le_rfl hge
            (fun _ h => by simp at h) hy
        · exact filterSorted_mem c Mi psi hiM hi_div hi_prm steps a fi targets [] A x ha
            hif hpw hge hmem hAlt hsq
    simp only [stagedEulerAt, eulerPassTR_eq c M0 ps0 h0_pr]
    refine hfold rest _ (fun s hs => hs) ?_ ?_ ?_
    · exact eulerPass_pairwise c M0 ps0 steps a f0 [] List.Pairwise.nil (fun _ h => by simp at h)
    · intro y hy
      exact eulerPass_ge_of c M0 ps0 a steps a f0 [] y le_rfl (fun _ h => by simp at h) hy
    · exact eulerPass_mem c M0 ps0 h0M h0_div h0_prm steps a f0 [] A x ha h0f hAa hAlt hsq

end SuranyiSieve

namespace SuranyiSieve

def k2_stages_0 : List (ℕ × List ℕ × ℕ) :=
  [(3248715131214219377320741340234705264189475290157952545520439, [45007, 45119, 45013, 45083, 45061, 45053, 45077, 45121, 45181, 45127, 45599, 45497, 45137], 1)]

theorem k2_sieve_0 : stagedEulerAt 4 2 5000 k2_stages_0 = [2, 3] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

def k2_stages_1 : List (ℕ × List ℕ × ℕ) :=
  [(3248715131214219377320741340234705264189475290157952545520439, [45007, 45119, 45013, 45083, 45061, 45053, 45077, 45121, 45181, 45127, 45599, 45497, 45137], 2885059581402553402455744138267535374626418711787101066806496)]

theorem k2_sieve_1 : stagedEulerAt 4 5002 5000 k2_stages_1 = [] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

def k2_stages_2 : List (ℕ × List ℕ × ℕ) :=
  [(3248715131214219377320741340234705264189475290157952545520439, [45007, 45119, 45013, 45083, 45061, 45053, 45077, 45121, 45181, 45127, 45599, 45497, 45137], 2570948388514168221772967233177244158776805702702206784001581)]

theorem k2_sieve_2 : stagedEulerAt 4 10002 5000 k2_stages_2 = [] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

def k2_stages_3 : List (ℕ × List ℕ × ℕ) :=
  [(3248715131214219377320741340234705264189475290157952545520439, [45007, 45119, 45013, 45083, 45061, 45053, 45077, 45121, 45181, 45127, 45599, 45497, 45137], 530155236699932127521587150635348928839237532383448682642565)]

theorem k2_sieve_3 : stagedEulerAt 4 15002 5000 k2_stages_3 = [] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

def k2_stages_4 : List (ℕ × List ℕ × ℕ) :=
  [(3248715131214219377320741340234705264189475290157952545520439, [45007, 45119, 45013, 45083, 45061, 45053, 45077, 45121, 45181, 45127, 45599, 45497, 45137], 1046579113197054321087691328011962737134136112771366777190875)]

theorem k2_sieve_4 : stagedEulerAt 4 20002 5000 k2_stages_4 = [] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

def k2_stages_5 : List (ℕ × List ℕ × ℕ) :=
  [(3248715131214219377320741340234705264189475290157952545520439, [45007, 45119, 45013, 45083, 45061, 45053, 45077, 45121, 45181, 45127, 45599, 45497, 45137], 2640171945358454653339756085002443347509017594499644667406390)]

theorem k2_sieve_5 : stagedEulerAt 4 25002 5000 k2_stages_5 = [] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

def k2_stages_6 : List (ℕ × List ℕ × ℕ) :=
  [(3248715131214219377320741340234705264189475290157952545520439, [45007, 45119, 45013, 45083, 45061, 45053, 45077, 45121, 45181, 45127, 45599, 45497, 45137], 1930770973016497920538608797734606875101960775004091435412223)]

theorem k2_sieve_6 : stagedEulerAt 4 30002 5000 k2_stages_6 = [] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

def k2_stages_7 : List (ℕ × List ℕ × ℕ) :=
  [(3248715131214219377320741340234705264189475290157952545520439, [45007, 45119, 45013, 45083, 45061, 45053, 45077, 45121, 45181, 45127, 45599, 45497, 45137], 562647452742902110548101676772740928374040380029644413260298)]

theorem k2_sieve_7 : stagedEulerAt 4 35002 5000 k2_stages_7 = [] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

def k2_stages_8 : List (ℕ × List ℕ × ℕ) :=
  [(3248715131214219377320741340234705264189475290157952545520439, [45007, 45119, 45013, 45083, 45061, 45053, 45077, 45121, 45181, 45127, 45599, 45497, 45137], 610955614205442500740199645549326185691926213216282905971501)]

theorem k2_sieve_8 : stagedEulerAt 4 40002 4999 k2_stages_8 = [] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

set_option maxHeartbeats 1600000 in
private lemma k2_ok_0 : StagesOK 2 k2_stages_0 := by
  intro st hst
  simp only [k2_stages_0, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl
  refine ⟨by decide, fun p hp => ?_, by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, by norm_num, by omega, by decide⟩

theorem k2_adv_0 : advanceFacs 5000 2 k2_stages_0 = k2_stages_1 := by decide +kernel

private lemma k2_ok_1 : StagesOK 5002 k2_stages_1 := by
  rw [← k2_adv_0]; exact StagesOK.advance (by norm_num) k2_ok_0

theorem k2_adv_1 : advanceFacs 5000 5002 k2_stages_1 = k2_stages_2 := by decide +kernel

private lemma k2_ok_2 : StagesOK 10002 k2_stages_2 := by
  rw [← k2_adv_1]; exact StagesOK.advance (by norm_num) k2_ok_1

theorem k2_adv_2 : advanceFacs 5000 10002 k2_stages_2 = k2_stages_3 := by decide +kernel

private lemma k2_ok_3 : StagesOK 15002 k2_stages_3 := by
  rw [← k2_adv_2]; exact StagesOK.advance (by norm_num) k2_ok_2

theorem k2_adv_3 : advanceFacs 5000 15002 k2_stages_3 = k2_stages_4 := by decide +kernel

private lemma k2_ok_4 : StagesOK 20002 k2_stages_4 := by
  rw [← k2_adv_3]; exact StagesOK.advance (by norm_num) k2_ok_3

theorem k2_adv_4 : advanceFacs 5000 20002 k2_stages_4 = k2_stages_5 := by decide +kernel

private lemma k2_ok_5 : StagesOK 25002 k2_stages_5 := by
  rw [← k2_adv_4]; exact StagesOK.advance (by norm_num) k2_ok_4

theorem k2_adv_5 : advanceFacs 5000 25002 k2_stages_5 = k2_stages_6 := by decide +kernel

private lemma k2_ok_6 : StagesOK 30002 k2_stages_6 := by
  rw [← k2_adv_5]; exact StagesOK.advance (by norm_num) k2_ok_5

theorem k2_adv_6 : advanceFacs 5000 30002 k2_stages_6 = k2_stages_7 := by decide +kernel

private lemma k2_ok_7 : StagesOK 35002 k2_stages_7 := by
  rw [← k2_adv_6]; exact StagesOK.advance (by norm_num) k2_ok_6

theorem k2_adv_7 : advanceFacs 5000 35002 k2_stages_7 = k2_stages_8 := by decide +kernel

private lemma k2_ok_8 : StagesOK 40002 k2_stages_8 := by
  rw [← k2_adv_7]; exact StagesOK.advance (by norm_num) k2_ok_7

lemma suranyi_k2_le_45000 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 45000) (hAB : A ≤ B)
    (hEq : A.factorial = (B + 1) * (B + 2)) : False := by
  have hsq : 4 * A.factorial + 1 = (2 * B + 3) * (2 * B + 3) := by rw [hEq]; ring
  have hm : A ∈ [2, 3] := by
    by_cases h0 : A < 5002
    · have h := stagedEulerAt_mem 4 2 5000 k2_stages_0 A (2 * B + 3) (by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_0]) k2_ok_0
      rw [k2_sieve_0] at h
      exact h
    by_cases h1 : A < 10002
    · have h := stagedEulerAt_mem 4 5002 5000 k2_stages_1 A (2 * B + 3) (by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_1]) k2_ok_1
      rw [k2_sieve_1] at h
      simp at h
    by_cases h2 : A < 15002
    · have h := stagedEulerAt_mem 4 10002 5000 k2_stages_2 A (2 * B + 3) (by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_2]) k2_ok_2
      rw [k2_sieve_2] at h
      simp at h
    by_cases h3 : A < 20002
    · have h := stagedEulerAt_mem 4 15002 5000 k2_stages_3 A (2 * B + 3) (by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_3]) k2_ok_3
      rw [k2_sieve_3] at h
      simp at h
    by_cases h4 : A < 25002
    · have h := stagedEulerAt_mem 4 20002 5000 k2_stages_4 A (2 * B + 3) (by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_4]) k2_ok_4
      rw [k2_sieve_4] at h
      simp at h
    by_cases h5 : A < 30002
    · have h := stagedEulerAt_mem 4 25002 5000 k2_stages_5 A (2 * B + 3) (by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_5]) k2_ok_5
      rw [k2_sieve_5] at h
      simp at h
    by_cases h6 : A < 35002
    · have h := stagedEulerAt_mem 4 30002 5000 k2_stages_6 A (2 * B + 3) (by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_6]) k2_ok_6
      rw [k2_sieve_6] at h
      simp at h
    by_cases h7 : A < 40002
    · have h := stagedEulerAt_mem 4 35002 5000 k2_stages_7 A (2 * B + 3) (by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_7]) k2_ok_7
      rw [k2_sieve_7] at h
      simp at h
    have h := stagedEulerAt_mem 4 40002 4999 k2_stages_8 A (2 * B + 3) (by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_8]) k2_ok_8
    rw [k2_sieve_8] at h
    simp at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hlt : A.factorial < (A + 1) * (A + 2) := by rcases hm with rfl | rfl <;> decide
  have hge : (A + 1) * (A + 2) ≤ A.factorial := by rw [hEq]; exact Nat.mul_le_mul (by omega) (by omega)
  omega

end SuranyiSieve

namespace SuranyiSieve

def stages_k4 : List (ℕ × List ℕ) :=
  [(141676876449541554792365136772533092814845371460431, [15073, 15077, 15031, 15053, 15061, 15013, 15017, 15083, 15121, 15451, 15259, 15091])]

theorem k4_sieve_ok : stagedEuler 1 stages_k4 14999 = [4, 5, 7] := by decide +kernel

set_option maxHeartbeats 1600000 in
private lemma stages_k4_ok : ∀ st ∈ stages_k4,
    1 < st.1 ∧ ∀ p ∈ st.2, p ∣ st.1 ∧ Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20 := by
  intro st hst
  simp only [stages_k4, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl
  refine ⟨by decide, fun p hp => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, by norm_num, by omega, by decide⟩

lemma suranyi_k4_le_15000 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 15000) (hAB : A ≤ B)
    (hEq : A.factorial = (B + 1) * (B + 2) * (B + 3) * (B + 4)) : False := by
  have hsq : 1 * A.factorial + 1 = (B ^ 2 + 5 * B + 5) * (B ^ 2 + 5 * B + 5) := by rw [hEq]; ring
  have hm := stagedEuler_mem 1 stages_k4 14999 A (B ^ 2 + 5 * B + 5) hA2 (by omega) hsq (by decide) stages_k4_ok
  rw [k4_sieve_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hlt : A.factorial < (A + 1) * (A + 2) * (A + 3) * (A + 4) := by rcases hm with rfl | rfl | rfl <;> decide
  have hge : (A + 1) * (A + 2) * (A + 3) * (A + 4) ≤ A.factorial := by
    rw [hEq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
  omega

end SuranyiSieve


namespace SuranyiSieve

def Residues := Nat

def Residues.getBit (t : Residues) (r : Nat) : Bool :=
  ((Nat.shiftRight t r) % 2) == 1

def prodMod (B k p : Nat) : Nat :=
  match k with
  | 0 => 1 % p
  | k' + 1 => (prodMod B k' p * ((B + 1 + k') % p)) % p

def allCover (t : Residues) (k p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, b =>
    if t.getBit (prodMod b k p) then allCover t k p n (b + 1) else false

def checkTreeList (fac : Nat) : List (Nat × Residues) → Bool
  | [] => true
  | (p, t) :: ps => if t.getBit (fac % p) then checkTreeList fac ps else false

def filterTreePassMulti (M : Nat) (ps : List (Nat × Residues)) :
    Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | steps + 1, a, fac, acc =>
    let fac' := (fac * a) % M
    let acc' := if checkTreeList fac' ps then a :: acc else acc
    filterTreePassMulti M ps steps (a + 1) fac' acc'

def prodMid (k b p : Nat) : Nat :=
  match k with
  | 3 => (b + 1) * (b + 2) * (b + 3) % p
  | 5 => (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) % p
  | 6 => (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) % p
  | 7 => (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) * (b + 7) % p
  | 8 => (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) * (b + 7) * (b + 8) % p
  | 9 => (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) * (b + 7) * (b + 8) * (b + 9) % p
  | 10 => (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) * (b + 7) * (b + 8) * (b + 9) * (b + 10) % p
  | 11 => (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) * (b + 7) * (b + 8) * (b + 9) * (b + 10) * (b + 11) % p
  | 12 => (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) * (b + 7) * (b + 8) * (b + 9) * (b + 10) * (b + 11) * (b + 12) % p
  | 13 => (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) * (b + 7) * (b + 8) * (b + 9) * (b + 10) * (b + 11) * (b + 12) * (b + 13) % p
  | 14 => (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) * (b + 7) * (b + 8) * (b + 9) * (b + 10) * (b + 11) * (b + 12) * (b + 13) * (b + 14) % p
  | 15 => (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) * (b + 7) * (b + 8) * (b + 9) * (b + 10) * (b + 11) * (b + 12) * (b + 13) * (b + 14) * (b + 15) % p
  | _ => prodMod b k p

def allCoverEven (t : Residues) (k p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, b =>
    if t.getBit (prodMid k b p) then allCoverEven t k p n (b + 1) else false

def allCoverOdd (t : Residues) (k p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, b =>
    let r := prodMid k b p
    if t.getBit r && t.getBit ((p - r) % p) then allCoverOdd t k p n (b + 1) else false

end SuranyiSieve

namespace SuranyiSieve

lemma prodMod_eq (B k p : ℕ) (hp : 1 < p) :
    prodMod B k p = (∏ i ∈ Finset.range k, (B + 1 + i)) % p := by
  induction k with
  | zero => simp [prodMod, Nat.mod_eq_of_lt hp]
  | succ k ih =>
    rw [prodMod, ih, Finset.prod_range_succ, Nat.mod_mul_mod, Nat.mul_mod_mod]

lemma prodMod_mod (B k p : ℕ) : prodMod (B % p) k p = prodMod B k p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prodMod, ih]
    congr 1
    simp [Nat.add_mod]

lemma allCover_spec (t : Residues) (k p : ℕ) :
    ∀ (n lo b : ℕ), allCover t k p n lo = true → lo ≤ b → b < lo + n →
      t.getBit (prodMod b k p) = true
  | 0, _, _, _, hlo, hlt => by omega
  | n + 1, lo, b, hcov, hlo, hlt => by
    simp only [allCover] at hcov
    split_ifs at hcov with hhead
    by_cases hbe : b = lo
    · subst hbe; exact hhead
    · exact allCover_spec t k p n (lo + 1) b hcov (by omega) (by omega)

lemma checkTreeList_eq_true {fac M k B : ℕ}
    (hfac : fac = (∏ i ∈ Finset.range k, (B + 1 + i)) % M) :
    ∀ (ps : List (ℕ × Residues)),
      (∀ x ∈ ps, 1 < x.1 ∧ x.1 ∣ M ∧ allCover x.2 k x.1 x.1 0 = true) →
      checkTreeList fac ps = true
  | [], _ => rfl
  | (p, t) :: ps, hps => by
    have hp1 : 1 < p := (hps (p, t) (by simp)).1
    have hpdvd : p ∣ M := (hps (p, t) (by simp)).2.1
    have hcov : allCover t k p p 0 = true := (hps (p, t) (by simp)).2.2
    have hmod : fac % p = prodMod (B % p) k p := by
      rw [hfac, Nat.mod_mod_of_dvd _ hpdvd, ← prodMod_eq B k p hp1, prodMod_mod B k p]
    have hhit : t.getBit (fac % p) = true := by
      rw [hmod]
      exact allCover_spec t k p p 0 (B % p) hcov (Nat.zero_le _)
        (by simpa using Nat.mod_lt B (Nat.zero_lt_of_lt hp1))
    simp only [checkTreeList, hhit, ↓reduceIte]
    exact checkTreeList_eq_true hfac ps (fun x hx => hps x (by simp [hx]))

lemma mem_filterTreePassMulti_acc (M : ℕ) (ps : List (ℕ × Residues)) :
    ∀ (steps a fac : ℕ) (acc : List ℕ) (A : ℕ),
      A ∈ acc → A ∈ filterTreePassMulti M ps steps a fac acc
  | 0, _, _, _, A, h => by simpa [filterTreePassMulti] using h
  | steps + 1, a, fac, acc, A, h => by
    simp only [filterTreePassMulti]
    split_ifs
    · exact mem_filterTreePassMulti_acc M ps steps (a + 1) _ (a :: acc) A (List.mem_cons_of_mem _ h)
    · exact mem_filterTreePassMulti_acc M ps steps (a + 1) _ acc A h

lemma filterTreePassMulti_mem (M : ℕ) (hM : 1 < M) (ps : List (ℕ × Residues)) (k : ℕ)
    (hps : ∀ x ∈ ps, 1 < x.1 ∧ x.1 ∣ M ∧ allCover x.2 k x.1 x.1 0 = true) :
    ∀ (steps a fac : ℕ) (acc : List ℕ) (A B : ℕ),
      1 ≤ a → fac = (a - 1).factorial % M →
      a ≤ A → A < a + steps →
      A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i) →
      A ∈ filterTreePassMulti M ps steps a fac acc
  | 0, a, _, _, A, _, _, _, hge, hlt, _ => by omega
  | steps + 1, a, fac, acc, A, B, ha, hfac, hge, hlt, hEq => by
    simp only [filterTreePassMulti]
    have hfac' : (fac * a) % M = a.factorial % M := by
      rw [hfac, Nat.mod_mul_mod, mul_comm, Nat.mul_factorial_pred (by omega : a ≠ 0)]
    by_cases hAa : A = a
    · subst hAa
      have hhit : checkTreeList (fac * A % M) ps = true :=
        checkTreeList_eq_true (by rw [hfac', hEq]) ps hps
      rw [hhit]; simp only [ite_true]
      exact mem_filterTreePassMulti_acc M ps steps (A + 1) _ (A :: acc) A (by simp)
    · split_ifs
      · exact filterTreePassMulti_mem M hM ps k hps steps (a + 1) (fac * a % M) (a :: acc) A B
          (by omega) (by simpa [Nat.add_sub_cancel] using hfac') (by omega) (by omega) hEq
      · exact filterTreePassMulti_mem M hM ps k hps steps (a + 1) (fac * a % M) acc A B
          (by omega) (by simpa [Nat.add_sub_cancel] using hfac') (by omega) (by omega) hEq

private lemma nat_eq_of_int_emod_eq {a b p : ℕ} (ha : a < p) (hb : b < p)
    (h : ((a : ℤ) % (p : ℤ)) = ((b : ℤ) % (p : ℤ))) : a = b := by
  have ha' : (a : ℤ) % (p : ℤ) = a := Int.emod_eq_of_lt (by omega) (by omega)
  have hb' : (b : ℤ) % (p : ℤ) = b := Int.emod_eq_of_lt (by omega) (by omega)
  omega

lemma prodMid_eq (k b p : ℕ) (hp : 49 < p)
    (hk : k ∈ [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]) :
    prodMid k b p = prodMod b k p := by
  rw [prodMod_eq b k p (by omega)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [prodMid, Finset.prod_range_succ, Finset.prod_range_zero, one_mul] <;> rfl

private lemma prod_consec_ge_sub_emod (k p b : ℕ) (hp1 : 1 < p) (hb : p - k ≤ b) (hbp : b < p) :
    prodMod b k p = 0 := by
  rw [prodMod_eq b k p hp1]
  apply Nat.dvd_iff_mod_eq_zero.mp
  have hi : p - b - 1 < k := by omega
  have hdvd : p ∣ (b + 1 + (p - b - 1)) := ⟨1, by omega⟩
  exact dvd_trans hdvd (Finset.dvd_prod_of_mem (fun i => b + 1 + i) (Finset.mem_range.mpr hi))

private lemma prod_emod_congr {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℤ) (m : ℤ)
    (h : ∀ i ∈ s, f i % m = g i % m) : (∏ i ∈ s, f i) % m = (∏ i ∈ s, g i) % m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.mul_emod,
      h a (Finset.mem_insert_self a s), ih (fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ← Int.mul_emod]

private lemma sub_emod_neg (p a : ℕ) (ha : a ≤ p) :
    ((p - a : ℕ) : ℤ) % (p : ℤ) = (-a : ℤ) % (p : ℤ) := by
  rw [Nat.cast_sub ha, ← Int.ModEq]
  exact ((Int.modEq_zero_iff_dvd.mpr (dvd_refl (p : ℤ))).sub (Int.ModEq.refl (a : ℤ))).trans (by simp [Int.ModEq])

private lemma prod_consec_symm (k p b : ℕ) (hk : k ≤ p) (hb : b + k ≤ p) :
    ((∏ i ∈ Finset.range k, (p - k - b + i) : ℕ) : ℤ) % (p : ℤ) =
      ((-1 : ℤ) ^ k * (∏ i ∈ Finset.range k, (b + 1 + i) : ℕ)) % (p : ℤ) := by
  have h1 : (∏ i ∈ Finset.range k, (p - k - b + i) : ℕ) =
      ∏ i ∈ Finset.range k, (p - (b + 1 + (k - 1 - i))) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hle1 : b + 1 + (k - 1 - i) ≤ p := by omega
    have hpkb : b ≤ p - k := by omega
    have hk1 : 1 ≤ k := by omega
    zify [hle1, hk, hpkb, hk1, (by omega : i ≤ k - 1)]
    ring
  rw [h1, Nat.cast_prod]
  have h2 : (∏ i ∈ Finset.range k, ((p - (b + 1 + (k - 1 - i)) : ℕ) : ℤ)) % (p : ℤ) =
      (∏ i ∈ Finset.range k, (-((b + 1 + (k - 1 - i) : ℕ) : ℤ))) % (p : ℤ) := by
    refine prod_emod_congr _ _ _ _ fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    exact sub_emod_neg p _ (by omega)
  rw [h2, Finset.prod_neg, Finset.card_range, ← Nat.cast_prod,
    Finset.prod_range_reflect (fun i => b + 1 + i) k]

private lemma allCover_of_forall (t : Residues) (k p : ℕ)
    (h : ∀ b < p, t.getBit (prodMod b k p) = true) :
    ∀ n lo, lo + n ≤ p → allCover t k p n lo = true
  | 0, _, _ => rfl
  | n + 1, lo, hle => by
    simp only [allCover, h lo (by omega), ↓reduceIte]
    exact allCover_of_forall t k p h n (lo + 1) (by omega)

private lemma allCoverEven_spec (t : Residues) (k p : ℕ) :
    ∀ (n lo b : ℕ), allCoverEven t k p n lo = true → lo ≤ b → b < lo + n →
      t.getBit (prodMid k b p) = true
  | 0, _, _, _, hlo, hlt => by omega
  | n + 1, lo, b, hcov, hlo, hlt => by
    simp only [allCoverEven] at hcov
    split_ifs at hcov with hhead
    by_cases hbe : b = lo
    · subst hbe; exact hhead
    · exact allCoverEven_spec t k p n (lo + 1) b hcov (by omega) (by omega)

private lemma allCoverOdd_spec (t : Residues) (k p : ℕ) :
    ∀ (n lo b : ℕ), allCoverOdd t k p n lo = true → lo ≤ b → b < lo + n →
      t.getBit (prodMid k b p) = true ∧ t.getBit ((p - prodMid k b p) % p) = true
  | 0, _, _, _, hlo, hlt => by omega
  | n + 1, lo, b, hcov, hlo, hlt => by
    simp only [allCoverOdd, Bool.and_eq_true] at hcov
    split_ifs at hcov with hhead
    by_cases hbe : b = lo
    · subst hbe; exact hhead
    · exact allCoverOdd_spec t k p n (lo + 1) b hcov (by omega) (by omega)

lemma allCover_of_even (t : Residues) (k p : ℕ) (hp : 49 < p)
    (hk : k ∈ [6, 8, 10, 12, 14])
    (h0 : t.getBit 0 = true)
    (hcov : allCoverEven t k p ((p - k) / 2 + 1) 0 = true) :
    allCover t k p p 0 = true := by
  have hk' : k ∈ [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by
    rcases (by simpa using hk : k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14) with
      rfl | rfl | rfl | rfl | rfl <;> simp
  have hkeven : k % 2 = 0 := by
    rcases (by simpa using hk : k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14) with
      rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hk_lt_p : k < p := by
    rcases (by simpa using hk : k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14) with
      rfl | rfl | rfl | rfl | rfl <;> omega
  refine allCover_of_forall t k p (fun b hb => ?_) p 0 (by omega)
  by_cases hb1 : b ≤ (p - k) / 2
  · rw [← prodMid_eq k b p hp hk']
    exact allCoverEven_spec t k p ((p - k) / 2 + 1) 0 b hcov (Nat.zero_le _) (by omega)
  · by_cases hb2 : b < p - k
    · let b' := p - k - 1 - b
      have hb'_le : b' ≤ (p - k) / 2 := by omega
      have hsymm : prodMod b k p = prodMod b' k p := by
        rw [prodMod_eq b k p (by omega), prodMod_eq b' k p (by omega)]
        apply nat_eq_of_int_emod_eq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
        have hb'eq : p - k - b' = b + 1 := by dsimp only [b']; omega
        have hcongr : (∏ i ∈ Finset.range k, (b + 1 + i) : ℕ) =
            ∏ i ∈ Finset.range k, (p - k - b' + i) := by
          refine Finset.prod_congr rfl fun i _ => by rw [hb'eq]
        have h1 : ((∏ i ∈ Finset.range k, (b + 1 + i) : ℕ) : ℤ) % (p : ℤ) =
            ((∏ i ∈ Finset.range k, (b' + 1 + i) : ℕ) : ℤ) % (p : ℤ) := by
          rw [hcongr, prod_consec_symm k p b' hk_lt_p.le (by omega)]
          obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hkeven
          rw [hj, pow_mul, neg_one_sq, one_pow, one_mul]
        have hl : (((∏ i ∈ Finset.range k, (b + 1 + i)) % p : ℕ) : ℤ) =
            ((∏ i ∈ Finset.range k, (b + 1 + i) : ℕ) : ℤ) % (p : ℤ) := by push_cast; rfl
        have hr : (((∏ i ∈ Finset.range k, (b' + 1 + i)) % p : ℕ) : ℤ) =
            ((∏ i ∈ Finset.range k, (b' + 1 + i) : ℕ) : ℤ) % (p : ℤ) := by push_cast; rfl
        rw [hl, hr, Int.emod_emod, Int.emod_emod, h1]
      rw [hsymm, ← prodMid_eq k b' p hp hk']
      exact allCoverEven_spec t k p ((p - k) / 2 + 1) 0 b' hcov (Nat.zero_le _) (by omega)
    · rw [prod_consec_ge_sub_emod k p b (by omega) (by omega) hb]
      exact h0

lemma allCover_of_odd (t : Residues) (k p : ℕ) (hp : 49 < p)
    (hk : k ∈ [3, 5, 7, 9, 11, 13, 15])
    (h0 : t.getBit 0 = true)
    (hcov : allCoverOdd t k p ((p - k) / 2 + 1) 0 = true) :
    allCover t k p p 0 = true := by
  have hk' : k ∈ [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by
    rcases (by simpa using hk : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hkodd : k % 2 = 1 := by
    rcases (by simpa using hk : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hk_lt_p : k < p := by
    rcases (by simpa using hk : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine allCover_of_forall t k p (fun b hb => ?_) p 0 (by omega)
  by_cases hb1 : b ≤ (p - k) / 2
  · rw [← prodMid_eq k b p hp hk']
    exact (allCoverOdd_spec t k p ((p - k) / 2 + 1) 0 b hcov (Nat.zero_le _) (by omega)).1
  · by_cases hb2 : b < p - k
    · let b' := p - k - 1 - b
      have hb'_le : b' ≤ (p - k) / 2 := by omega
      have hsymm : prodMod b k p = (p - prodMid k b' p) % p := by
        rw [prodMid_eq k b' p hp hk', prodMod_eq b k p (by omega), prodMod_eq b' k p (by omega)]
        apply nat_eq_of_int_emod_eq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
        have hb'eq : p - k - b' = b + 1 := by dsimp only [b']; omega
        have hcongr : (∏ i ∈ Finset.range k, (b + 1 + i) : ℕ) =
            ∏ i ∈ Finset.range k, (p - k - b' + i) := by
          refine Finset.prod_congr rfl fun i _ => by rw [hb'eq]
        have hmod_symm : ((∏ i ∈ Finset.range k, (b + 1 + i) : ℕ) : ℤ) % (p : ℤ) =
            (-((∏ i ∈ Finset.range k, (b' + 1 + i) : ℕ) : ℤ)) % (p : ℤ) := by
          rw [hcongr, prod_consec_symm k p b' hk_lt_p.le (by omega)]
          have hneg1 : (-1 : ℤ) ^ k = -1 := by
            rw [← Nat.div_add_mod k 2, hkodd, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
          rw [hneg1, neg_one_mul]
        have hlt_b' : (∏ i ∈ Finset.range k, (b' + 1 + i)) % p < p := Nat.mod_lt _ (by omega)
        have hsub := sub_emod_neg p ((∏ i ∈ Finset.range k, (b' + 1 + i)) % p) hlt_b'.le
        have hneg : (-((∏ i ∈ Finset.range k, (b' + 1 + i) : ℕ) : ℤ)) % (p : ℤ) =
            (-(((∏ i ∈ Finset.range k, (b' + 1 + i)) % p : ℕ) : ℤ)) % (p : ℤ) := by
          change (-((∏ i ∈ Finset.range k, (b' + 1 + i) : ℕ) : ℤ)) ≡
            (-(((∏ i ∈ Finset.range k, (b' + 1 + i)) % p : ℕ) : ℤ)) [ZMOD (p : ℤ)]
          exact Int.ModEq.neg (by rw [Int.ModEq]; push_cast; rw [Int.emod_emod])
        have hl : (((∏ i ∈ Finset.range k, (b + 1 + i)) % p : ℕ) : ℤ) =
            ((∏ i ∈ Finset.range k, (b + 1 + i) : ℕ) : ℤ) % (p : ℤ) := by push_cast; rfl
        have hr : (((p - (∏ i ∈ Finset.range k, (b' + 1 + i)) % p) % p : ℕ) : ℤ) =
            ((p - (∏ i ∈ Finset.range k, (b' + 1 + i)) % p : ℕ) : ℤ) % (p : ℤ) := by push_cast; rfl
        rw [hl, hr, Int.emod_emod, hmod_symm, hneg, ← hsub, Int.emod_emod]
      rw [hsymm]
      exact (allCoverOdd_spec t k p ((p - k) / 2 + 1) 0 b' hcov (Nat.zero_le _) (by omega)).2
    · rw [prod_consec_ge_sub_emod k p b (by omega) (by omega) hb]
      exact h0

end SuranyiSieve

namespace SuranyiSieve

def tree_3_00 : Residues := (0x4bd7f9efff9af54db1e987bdf09731edfdefdeffaf587e4d1e2abeff67cdf7b34b9bbbdc77eec8eed5d2f78fffbded2dccfd3dbafab87bd5eeae5ef172413fc7eaddf0bcf7e3f96b0ffb559aba85cb7a707692ee5ffdfbfe57f2dd35ef7dfbb7f4fa1fde7f43a865fe5f8747df35d475fb7eeedf2ae6bfebf3fffb9f759eded6dd5dabb5ad9e777169f1b77d1fcfdbf7577aecfe0e976fd4fc77abc9e9ccd435459ddfde9e9f7219fbb99b3b37acb5c4e7ee64c8a5df6d7fbe7fa385fbbf3f26cfffd3fb9ce613e4deeecebdd99633bbccd7acfba764adf7fbabfddb6ae72d4dcef1fac47b2be4febba37af7b5fbe3a6774eff965ff3f7b6f5eba5f7d49befe5fdfbddd60e9efc0ff507aff65deacc2e4ce6f7f9ef25a67e8cf9fabbed26be25bdd2dfbec7b3dfbbcb3efa7fabcf7ef1fdafe4bd61f1bbeabefdddff3e7fdcd4df71af1aeefd0b97fd2e23725b3f7fefffd93bfffaff64dffdd57c4edfadd2f3b1b6d599f7ef66316f6f65217fe8fffdfaebf7e6777ecdbf9ffffff9fdb37eee67efd75fbfff17fe84a6f6f68c66f7ef99ab6d8dcf4bb5fb723eabbffb26ff5fffdc9bfff7fefcda4ec474bfe9d0bf7758f58efb2b3bfe7cffbbbf7d57dd8f86bd27f5bf8f7ef3d5fe5f7cd3ddfbcde37dfb4bbda47d64b7dd5f9f317e65a4f79fef6732743357ba6ff5e0aff03f79706bbbdfbfa7f7d92befa5d7af6defcffa69ff72ee65c7dfadef5ec5dd7f27d4de235f8f73b2b4e756dbbfd5dfefb526e5df35eb33ddcc699bbd73777b27c86739dfcbfff364fcfddfa1c5fe7dfeb6fba5132677e723ad35ecdcd99ddf984ef9797bfbb9a2ac2b339793d5ee3f2bf6e9707f375eeaefdbf3f8beed8f968eee79b5add5babb6b7b79aef9dfffcfd7fd6754fb777edfae2bacfbe2e1fa7fa615c2fe7bf85f2feddfbef7acbb4fea7fdfbffa77496e0e5ed3a15d59aadff0d69fc7ef3d0fbb57e3fc824e8f7a7577abde1d5f5dbcbf33b4b7bdfff1ef4bab771377ee3bddd9d2cdefb3e6ff7d5478b27e1af5ff7bf7bfb78ce90fbde1978db2af59fff79febd3 : Nat)

theorem tree_3_00_zero : tree_3_00.getBit 0 = true := by decide +kernel
theorem tree_3_00_cov : allCoverOdd tree_3_00 3 6047 3023 0 = true := by decide +kernel

def tree_3_01 : Residues := (0x3687bfe6b72f72feb949698fe0bebaeef57aac6fadff76bf7cf13b530fde475c7263d7798f59b36f31ebf3522675fc7bef3bf9b6e7e2dec75be6f7b3d2fe7fe7c24f7fe61f6eddcdf9de0adba3defffca5affb6f5f97e49157d99bcbcacf7ffb534ee5ef37c5d3feae5e5ea3d3cfd7305dae3e637cf3f596430d76f619f9d7ffbf77a4af4ebc5dedd6f5fcfedf1b32bf179739f40e3c1679e7aceacff7fbe7b6699a73db16d77dfb0f4d8c6ffffffadfbd4ffbdeaf5d2dbef337ef37f61446d7e9713127fd59d7f77a8afbd1fdf7aeeebf5d1d3ae7df9bbf43ff9fa7fbfbbef9bdf57eef7bdf5e6b577d7ef87eb4f77779f3d7f7afe3f7fdfecdef9ba3985efbf2a6fbf3b2d115ffdfb5f6beabf7e7bb6a957df3bf9af60aff34cfe571eb5f39f2e7efeaf6ff35db7cf7df93ff9f6d9f7e76acddf4bae21d548ef7b2b3b37ddefff67fa6bf9d6aefb6e94bffb6ef8f5ffdfefd3b7bafbc974947b3cb5df977b1faa9a75dedb996fc6b27ddbfbeaf37ad9f969f2e2febae20475d7f474f969f9b5ecf57dfdbbe4d63f699db7bae5955f8dee9fbad3cde292e93df5dedcbf7fbffaf1f76dffd2976df756b9fd65fe6fff7bbecdcd4def712ab8475d2fbb356e7ef9b6f9ffc9fbef3edbacff6f57f7e74f9cfad78ea7f32cff506f59fdcfbea956dde7efd57d6fadfbffa88b4dcfdf654fdf7a19c5d9f7b37fbfefc7f5efebcf9eeeef2d7e1f7ebeead67afbdef77eafbd9f7ddfdfe5f9ffc2fdd9fbe75cb8bafd7775efbf8bdf515eefeb9abfe48c8e97eb62286fecf7eccf7db4baf57bdff2bdfb5ffffff631b2f0dfbeeb68dbce59966de7dfeff35735e79e683c702f9ce9e8fd4cd8fb7f3faf6bb7ba3d72f525eefdffeb9f986f6eb0c269afcf3ec67c75ba0cebf3cbc57a7a757fcba3ecf7a772cadffef353d3d99bea8927e9faf6dff5a53fff7bc5db507b9fb3bb76f867fef243e7fe7f4bcdef67dae37b47e76d9fdcf7de3fae644acfd78cf6cd9af19eebc64e3ae27bf0cadc8f3efd6effb5f6355eaf775d7d07f196929d7f4ef4ed67fde16d : Nat)

theorem tree_3_01_zero : tree_3_01.getBit 0 = true := by decide +kernel
theorem tree_3_01_cov : allCoverOdd tree_3_01 3 6011 3005 0 = true := by decide +kernel

def tree_3_02 : Residues := (0xefbece47fe880df454f7f57e1efd37cafbedf513ba2f73e4f216f59ef8dedff03f6a59ffdb7b77fe5b4fcf583c0bfce37efdd5cdda935dfffdddd400d73f8b37df9f7f9fcb6f7bddf22b781bebad2beaadbd2fd919f1ef365ffaff7af3b09f7bffcffbbe2f2fd7ff77b782b7ba7fa1bf7c66ff9faeae38fbb00ddc1d6b7d3142d5f6eafd9f91b8b9acffedb7f8ec79bfdfe9f6eebca267f51ed7d9c8fd4b5fd4bd3e7777fb662bdddd3b7a3efeff3c97fe78cee1ff2189bcffa56dbb371f6e74dbbf5ebbd7aeaacbff9de697af9ef2f6c75fab7bb95d7bee73fc3defefce9799136543f95f7c8f7d725aec3c6b37196f563de93bf4ffb3f5173fdddd6fdebd9ff6bbd97feff8f25ffcada6fd2f7f5fff2b76e6dbc19f3fd7ff3795f6fbdfade7db23e6df7d66946b5dea56cfbb0fabafabda7337b7cbdb335deeddffe1f23c7df6d5fbc339feebfcfbfdfde9ff7ce4af7bfd78b6bff1d67f9f24ff79fc35ecc711bb574bf1deb10f6faad9bf3efde7ee72fce5bf9f67adef4dffffecbded79be7f69cfd39df9efdf3f66d57dbc235ee3f4bab76238cdeb0fe7bfc93e7f9ae3ff5b47aff7bd49cfbfe5efeff7cff5dfe730f7eadbef8f13e1ffeeddeeb336f4fb7b3396f57d757c377cda95eeb58a59afbed9f136f9ed7ef7dbea7b3ffaff3e60f6d9dbb53ffebfbd2fd96d4ffe93c7fdffa6f75bfe6f5efdaeeeff3a2bf37fcbf725ef1abda63b358f0dd693afbc4fbea7f0a9b2267a5cfdfdef0ff39df7aea777b57eb8dbd3de7d7a59ee7ff4d55d7af75ebf76cb9dbe3b376da97fcf64613fe1dcc79ffa4f3fdfdf17b72eeef519b7fbbb9f2f4afeb4afc4e6fade2bf9914f5ddbe5feff678dc7fb6dffcd6747627e6fd5dbead0a32fb5ae0eec0377c71d5d7e7fd98fbf617f977b507b7bbffafd3d1f77fcfff7be4373d7bfd7fe9b3de3e626fd2f6d55f52d75f607b513eef7bdb4fe7fbe7efb347f3ac00aeeefffeeb256eceaefdfb1cff40f06bcfcb69ffbb7b6ffe695bf03fedec7de6bda13c9f3bd17722bedf7d4fb2fde1fabfbca8bec045ff89cdf7dd : Nat)

theorem tree_3_02_zero : tree_3_02.getBit 0 = true := by decide +kernel
theorem tree_3_02_cov : allCoverOdd tree_3_02 3 6053 3026 0 = true := by decide +kernel

def tree_3_03 : Residues := (0x6fbd71cba266fdebbff9d9fb3ea41dff4f1e1ebebf8de7da7a7d7db7fece6bbfbd5bbef7dcadcdb5cfdebafffb88ffdcfd66ee503ca63ef5757ff46f777b9afffbcefdfb9625b7fbbdeebfed9d978b0fb5d3e8ef3bae5b40adb7bdf7673f7ffd0ed5ef1da6db74d8bf9dab7cd397ebceb76ee9d5fc655f7b3dd895befcaab197ed22f71fb707eb13c177671eefe6fd777fe7fe7baefc57cfdb75e55e7580b9f5fdeaef771ffbaf8f75fdfd9bffdbfb3cfdeb59b33fcaffb5e6fd6d2d4db8dfe3e3a14dd7f29fe795fadefffaf99d7cf7b53a977273ff5e9d5de9ed6dccef9f6e7bbc481af1a0578e7f11bbe3fac9b187ef965fc5bb5f73ce4bbe36b3ffbdb896f8b7d8d3777ecdbf2ffd61fb77164bf98b8b97af771e477f6bffef3bc57fdfcffbf725f9bafeebdffc0ed1cd3f9cc5f935bcc3cffbb8eced8ff03b5fac9fd156fee7ace3cfefd3ccaf75e35bb5b973ff8fee3fceec376e7fb85bc5c6c5b9e777d4f2df19bbfdfefdbad7bcfe87a7e5fbdf1fd733bebd7b4f57c99ec3fffc37993eaf2debd7dccebf8fbdfa7e5e17f3deb5dbf7fbfdd98fb4f2beee79da363a3da1dfe76ec3773fc77f1ffce9daddac7aef533cbf7f3c735e77f6a8bf935fadc0ff1b7371ddff3c33dac9fa339fcb38b703ffbd77f5d9fa4efdff3fbfea3dcf7ffd6fee278eef5e9d1d19fd268eedf86bff4fdb37eeecb1bed1f691dbdffcd6c7dd273cefadda3fa69f7e18d935fc7dd88fe71ea058f58123dde76f9f733b6b797bab97affce4ee95cadef3eb99f5fff7b5fa9e7f94febb285c7c7fb1db2b4b6bf67adff53fccd9ad7bf3cdfdbffd9bfbfaef1f5dff8eef757bfaf9d01ae7aa7aedbf3ea3f75de7fe7feeebf67f778e6ee83c8d7e0edf8ef44b7e98d553f7da91bbcdefaa63fab9776ed73d7e9cb3ed5b9fd1b2edb65b8f7ab70bffefce6efbdedb502da75dcf717cbadf0d1e9b9b7fd77bddfeda469dfbf73dfff59deeef62ffeaeaf7c653c0a7766bf3bff11dfff5d7bf3adb3b53bef7ddabdfdd6737fedbebe5e5be7b1fd7d7878f2ffb8257cdf9b9ffdd7bf6645d38ebdf7 : Nat)

theorem tree_3_03_zero : tree_3_03.getBit 0 = true := by decide +kernel
theorem tree_3_03_cov : allCoverOdd tree_3_03 3 6091 3045 0 = true := by decide +kernel

def tree_3_04 : Residues := (0xaa4667a771cb8ff370edfefa3bcb6bbd97f5cebf6d69ddf6bf738a7fedf1fde1eeeff7ff6a5207fb777ff5e663a6d3fe73e7fceedef291fb38e969fb1bcbda7cff7befa8a754f7fe765dabd6eebcddf45de66bd5fefdd4e5dacb21fe54c85fdf63bd31ff18e7e457fcd7debef7564efdbff537bce5336f7c7ff7bf6e3abd7e6fd07fe6d7ef85fda7ef9ef79357bf75e5ffd1fb6bfcdbebfb5a1e7f3be466bcda391ae3df3f3d77ff571ed6f2db736db41be5b67fedfdcb1befeb42339c6f7c49dfb6eb1f7bf33fbffe3d52fadfee2d7ffad36676ff8db3949aff1ef72d9afcfe7e7ffe7d9dddfedfeec8f2f44c5d47d6727b07f1df7f6ecdf75ee36ef97feed34dbbfd7a66bb575b33f10b5bb95dee45b61db903f761a97defd5c77dd2b46b7933dbdebd9ff7c673fdfd7fd54bf73f7e7ff96bffeff29ff767bd57976dbfbe3e57f627bfdd9fce73f7df5feb77dade02b77deb7fd1be55897e61efacd737ecaee65aaaeecdbef1baed141cdcf27f6e95bee177bbc98d53edb2feef7bddfd36df2ac64f77ba1df6a5dbf93cece0a2dd763df6cddd55699dd4dfb3acd7de19fa46a9f62ffb5efbb501ed6fbb5febefbf39cfe6eff791bfa9f1f7f6dba7aaf79bbfe53fdfff5a7ff9fbf3bf4aaffafeff398fbfe6f5ef6f327b58b52efb8eafdefa561bbf0276e1b689deea776b423f336bab75997aff76cb2ddffa7ddb1debbecddbfbee3f837939af8ae8c8bd3c4ddfedfeeee6f9fff9f9fcfd66d3bde3fd64a736c7fdb99b2d7ffad1dfed7d2af1fff7f33f7be35db7ee48fbd8e7310b5fdf634efedff9b69f60b6db3b6d3dade3abffbaf3f3ef1d62716cf5989f73f9e16b7f5f6cff5b7e2ffe9ebbf7ab27bde7df96fe87dfad9ff82fd9faf571dbf7bff8fbdb329cf7b2bff6fdc9abbdf5efacffa89f9c63fe32f71befe84ca9fe134d6e9caefdfeaf599ee8beecf5ddaf56e9b9ffbcab9457df7bfcf96f4f637e5a5c737e253deddcff9f39ff2d97199ebffbbb7f81295bffbfddde1efe3edff9473bf5beee5adbf5cebfa6f75b4f717dfedc3b3fc74e3b97998955 : Nat)

theorem tree_3_04_zero : tree_3_04.getBit 0 = true := by decide +kernel
theorem tree_3_04_cov : allCoverOdd tree_3_04 3 6073 3036 0 = true := by decide +kernel

def tree_3_05 : Residues := (0x1eafc7b1fb0fb197ad5e10b96faef8e2ebb7df23c1b11afedef59bfe87ebaff366ef9fbf4f2dcfbcd5d96426ffa7def80df7e7368fb7793ffedf832d4fd3477dc7ff8bbd763fee6e563aa46bac9a5b977f75efadf9eb9d299de3b7ff90abf9aedd9737bed6d74e39f78fa7b57cd7effcefffffafb7fbffc8a7dfdfd59a0e1b5dded9a4e983b73b7e9fde7f6bffdeffcf0b79b7fc9b1bdfae49d7eff3fabdfdcff69fdff1ebf7a7b9e002dd93759f5b7e34e87ddc3ad0f7997afcca7627b6c2417fb9ff28b66f7fb7e75f5bfddd36ededb8dd62bdbff9d7fffcff65f15fcfde8dcbf4ffb35ebbcabfbbfd57f7f69f6f3db2fb1f7bd1f170a58e2fdafe7efc6faefddbb4fb5a8edf59e5cb7fbfdd8fdf795e635b59fbd528ddebdcd3fefecf5e677e5718bdd4f63e6ed9d6d953ffe92f98fb6374ac4a4ffbbfbbd83e9bbbf4ebebf1be51f06f19afc0fc97dfff79deab3bf7d9bdfbf77aee7bb24fdd6cbf0fd65b7d33bbb9aff37e9c17deebf0f9dfbb0db86ff7aff7ff95bae5c7796dfffeda7b8e9d76a7ffbfd7bfd876c377ee7c3f5defa0e5fb3fd6777732fb69afc3f4daefc93779dd7bbf7ef66fbf7355ee7bffefa4fc0fd663d83e29f63f5f5cbf7765f06f77f77fc948d4bb1b7c67d25fff2a6dae6dd9f1bcaef463a9fb99ebcdfdff2cef5eec52af7e6b6b19ea7befc6eff7fb4e9e6bedc56b7cb76efdd7d8fdf9fd6fd1c6943a3e2f7be37d36f3dbe5bfbfaaff77f54f75eb37fcbf4ec5efcfea3e9bfcffffae7ff6f51aec76deddb2eeff6beb9fb7fbd9b453fe77fa090db791b94cfd7a67bc2d70eef85cb1fb6be6bb26ed001e7797bf5e3fefe5bfcefef57f3fdfae49d7ef6364ffb67b43cffdefff5bf9efe5fb73b7065c966deeeb61c166afefef944fff7fb7d7ffffdcffdfacfab797c7be71cbadadf7b3a6edd67f5427ffb71ee652e75e7ed7debbfba76964d7589571a9d9dff1baf747ff8efb8b2fcad307edfff27bb7c5b39fbec07def97fd909a6eacf7ced3cbf7e7dd9b3fd75f85ff66bdedfd62360f13efb75d1c7dd7da7421ead7a637c37e378fd5f : Nat)

theorem tree_3_05_zero : tree_3_05.getBit 0 = true := by decide +kernel
theorem tree_3_05_cov : allCoverOdd tree_3_05 3 6089 3044 0 = true := by decide +kernel

def tree_3_06 : Residues := (0x6ebef7ebea2f72bd57dff3196fe7568af77ee7dbf34ff7fa3d7ebbcfc55ab63ec957abd7cdf7eb677fa6e76ffd1e6fd36632ae37bdc9ffb7bb27adf135e1f9bec1b915f55f4ed6769c763ffce1d6bffeeb7b7f9fddc9d47bdfffb2d7f719f6b6bafebc1ef77e7c69bbe2d5fcfbad8febfcfcdfbd50bdcbb6a271b79eccff7dfd4927ee5df8147170b14a77d92eff4cdff7fe07eff7fecfb3d9ba9e8eda946cad572fbff5ebd675ffbbcb5c7fef5aeb4cbbefefd9f73f9f7f73bb66bd3ecff77e66faf8ff7b499fe95dcbbdbbb7976f310cd61e7a5bd6ef2e4d7ffb6733fffcec57feeeb6f99a7afde9f8d4a4efdef570eedfc7b8eff7ed7d57cb947833c7fef0d1bdfb3bf317e39ff372b7bed3ec1b9ef3f1978e76fd794779bf3bff916c3deb65fdaff11e7bd8bfff979ee79ff8779bf3ddffb7725b13fffcc959dcc6f855fa9fbf96cc6d1dffbfcdff7d116e6ea333bbe6e1f73b73af05d7eb4aff21f6fe8caf3dfbe346f97ae1ffbffaba655ec3f78755df23efc4effafff9fff5ff723f7c4fbaae1efc37aa65d5ffdff875e9f62c7dfbcf5317f6f84ff52d7eba0f5cedcef8767ddccc5767688beffb3fdffb8b63369fdf95faa1f633b9a933fffc8da4eedffbbcfd9ee1ff9e779e9fffd1bde788ff5bfa6d7bc3689ffdcfd9ee29ebf6e71e98fcf79d837cb7ded4ecff9c7e8cfdcdfbd8b0f7fe3cc1e29d3eabeb7eff71de3fb770eaf7bf7252b1f97bf5e599f6d777fea373fffcce6dffeb274f76bda5e786b308cf6e9edddbdd3ba97f992deff1f5f667eeff37cbd66ddcefef9fcef9bf7f7dd32d75af7fe3ad3ddffae6bd7affdf4eab536295b71795d9bcdf37feff7e07feffb32ff749bee528d0e8e281fba77e492bfbeff3379ed8e456dd3bd0abdfb3f3fd7f1b5df3fab47dd963e7eef783d7f5d6d6f98efeb4dfffbde2b93bbf9feded77ffd6b873ffc6e396e6b72faafa89d837d9f87ac8fb5e4ddedff93bdec754c66cbf678bff6e765fee6d7efb3ebd5ea937c6d5aa3f3dd7ebc5feff2cfdbe77eef516ae7f698cffbeabd4ef457d7ef7d77 : Nat)

theorem tree_3_06_zero : tree_3_06.getBit 0 = true := by decide +kernel
theorem tree_3_06_cov : allCoverOdd tree_3_06 3 6043 3021 0 = true := by decide +kernel

def tree_3_07 : Residues := (0x3ff9b7fe9f3efbfff82967a5fffcfbedb537f6c09aca9ff7dbf83f6f27b3db59cdff1fcbedd1b9f6fb6bb57fcb5e81ffbfbbb7d9c7fb1aee6d7bb31a2eefc3c973bdf9f3fee3637e7407f47eb9ea7f96bdb5dfe6f66f75def539df65eeb7a7e95ae4ef174f46a2cbdc96af6bfb5df5f5d871f7ab669b9c0ca177ecd7438fbb731fbdf4ff629144fe9198f957ee9df5daae1ff56bbedff21befbf6598ff7fabbff35df7b26fcf7adbef9e6d36a2f9cef7bbdae5bf5bfcf7b14ff5c9b70f32fe8ef4352dcaebb3b6faffdff7f5befd1ede3bf6dffeb757eef7a59add9d35f7e9adfbee8abff7b717a6a3ad8beff5b74ebb6b755dfd6e69477fe8389eb27f2e78b6fdd793cbfa9ffcf5feffcfbea7ffe69778f7ff7dfcdb093fcff71fa7f7cb3eff82e7fef3bbfaad2e8efb5275d924f7d7bb7733f437bfd7ac8da8ded7cf3fa918fcdadbd8f2d77fcbb7f6bb7341bfa4fdbdbcfcc3fffdf8bafefb9797aeb876bfbc8ebdcbd8ea9dbeb99c740545b3779fbb6fdf7bef2eeabd5774f7defbf6ddf9eecda2a02e399d7db9571bd3bd713dfd6e1d75e9e9df7f5d1fbfffc33f3dbdbf25fd82cedd6fedd3feeb4f1bdb5b3f1895fcf3eb7b15b135ebfdec2fcceeddebef249bae4adf7174b55fddcf7fe741ff7cd3efe5f8eff3fc90db3fbeffef1ee967ffe57df3ff7faf3ff95fd3c9ebbf6d1e74fe4d791c17fee29676bfbaaed6dd72edaff7d1b5c565e8edeffd5177dfb597efacb9bb59a5ef77eaed7ffb6fdc7b78bf7dafeffbff5f6dcdd753b4ac2f717f4cf0ed93aff28def3fdafda75bddef739f456cb679f7db5ef3f64defbacffdd5feff19a6fdf7d84ffb7dd6aff8755bafb977ea9f19897f228946ff2fbdf8ceddf1c2eb37ee853039d966d5ef8e1bafafbadfd6f5693bd34562f2e8f7275a97e5ed77a6fb9caf7baef66f67fbadbd69fe579d7e2fe02e7ec6c77fcf9fbdce93c3f77458cddeb67758dfe39bedddfdff817ad3feadd6df6f9d8bb7d3f8ffb39adbcde4f6fc1fdbeff95359036fecadb7df3fffa5e6941fffdf7cf97fed9ffd : Nat)

theorem tree_3_07_zero : tree_3_07.getBit 0 = true := by decide +kernel
theorem tree_3_07_cov : allCoverOdd tree_3_07 3 6007 3003 0 = true := by decide +kernel

def tree_3_08 : Residues := (0x53eabaf3fe8bcf3fde1d13dfbff2bf97f3d7d1c97df7feffb243feaa7b7fbfebb44ef3d933f79befe3dffead869769c4477cbfff5d7ffdcbb577fff9d92c6ef9bb9afffefffc79b72feabb9d7239d9b97c3f3d5bda9d5c3d11e5fe55ddedaf5e37ffef7b1bebb7dd6ffbf71effd51edf55897b1ffef869f6aaf26afee27ee7ae7df84478fb4f9bb9a6f7b9de7f2f67b5d74ea9d5d4ffaabff72edd9db7e99be3f8efcc76fdd4f608f7443e7f3ff6a3dfdf5cf4b35fa984dc8a3db356fe6c7a9d7dbd96dd5ff3ffe8f82fbf5e26fecfbe7ae7bfe5fff1fefb77a98cbccefe4cdda77af7e46e1eceefb75addae29dfbcaecab6ea63c95bfbb3ebf5967fd95f3f8f589fdebf97e4f7f67455adbf5db67dd368f86976c8ebfbe59fd6a89bedfe6d1fb679564f9ecdbdc27837fcbc239bac7ffad2b571fe7637fd3bae94d7776ee3fef6df187e6f4fbe79ecc5ffcf7dbf9c79f6aabf2d733f9edde53fe6db9b7de37ac37acbd07d64bfb7f7aad7b4ffced3ddf3bf5bfbff69757dfb6b5ea5a57ad6dfbeae96ffdfdafdcfbbcb73ff2deb55efedfd26be0bd35ec35ec7bed9db67fca7bb79fcceb4fd556f9e39fdbef3ffa3379e7df2f67e18fb6f7fc776eeeb2975dcbfec6e7f8ead4b5ffe35d9c43d3fec1e43bdb379f26a9e6df8b67fb7d9156bf9a7dfd7136e961f16cbbe6dbafdb5aa2e6fef27e9fd7bf91af1fcfa9bfe69afd7cddfda93c6576d53753dfb9475bb5aedf773787627ef5ee5bb327f733d3195eedf7f8fffa7fde75e7df37f647afdf41f17ffcffabb69bdbeb95e367f6acdbc513b2195facd2f3afbfbc56ffcfe7c22ef106f2bbf6e33f71fc7d997edb9bb74effd55ff2bab9572ebade6f4fe7b9def659dd9f2df1e221fbe75e77e477f564f556f961f7ff8de91aafb78abff78efdff6bbedd7d8def7ffec7af5b7bbaa7fa788bc3ab95bdabcfc3e9d9b9c4eb9dd57f4ed9e3fff7fff59dd9f76349b9fffeeadd3bffebafffd3ee22396e961b57ffbc7f7d9efcc9bcf722dd7fdfede557fc24dff7fefbe938bebcfe9fd4ffdfbc8b87bfcf3d17fcf5d57cb : Nat)

theorem tree_3_08_zero : tree_3_08.getBit 0 = true := by decide +kernel
theorem tree_3_08_cov : allCoverOdd tree_3_08 3 6079 3039 0 = true := by decide +kernel

def tree_3_09 : Residues := (0x17dd5f7dbf752137e8d7fd7a9965a8bbedde2f22b8fd5ae954f5ee81f56af67ee16144d67a61d5b7ae0cbbfe34fdde0a79dd775d6b7cffaa27beb57618f71bfa6b9bbb671bffbfab6b63fffddf72b6dedf64ff33fef5ff9cbe5dbfbb377f5dbfffdbeeed9d7b13be99b1ea583fb78f3c9ea1ffe60f2affbd7fdd33f1bc36fb6f0be88d59d37476fbf8dff3f5cbed27559bf1fb67ff76bff5cf79feda6fbf7ceec7aefedfdfeeeeed7f6f1efb715ffddfdf6f9b7cf3b4f5ec69defb9f73fbfd1dfbdefbd9fcbf29d91bbc37cedf1d9ff777c6bf7cfdfbfbd0eef3c5cbbbdf56d6eb3f3d349fab6b0d4b269d8c9659d7efdf853e75fb1d53fcff51f5cd2a4ddff6afdd7f7e571b9ff9f6eb52f752db9eb16f778afcaeebe9f27a7bbefe7b67b4be9777f4ffb89ab7b7d35ff0b5e8c35f799c5cfebfeff7e9ffd735f8fd4fa7dbdfa9ecff256f7beb35fea0ddb7ff7b655acf526de69229fe9ffe5ff67cddfdfe929dca3fce8efc597fe908dbffed5e155f066dfd35c1f773daafd2fd56f3bbe0eb2fed983eaa1eadfff6c425ffa68fdc5cff14ee525fefeecf9bfe9ffe5fe51259ed92bcd6a9b7bffb6ec15feb35f7bda93fcde57ef6f97cafc7eb3affe5fbfdff5fce8e67beb0c5eb43feb2fb7b56477fcbfbba5f4b79b79fdf779793e5f5dd4fd47bbda35e76d2bbd2b5dbe7fe763a9fbfaefd5bfeec952cebe2bfcff2ae37eb9f287efdfae69a4c6e5934ac35b57e4b2f3f35dadabef774e8f3ddc2f7f7efcfbf58fbbbfe6e3edcfb0f7626e53f4fe6f7def7ee2ff7f3be77dee58debcb73cfb67dbefeeffea3b7de3dbfadddddfefedfdd78ddcfbf7d96dfe7bcebff5bbff9b7e3f66ab92df4ebf3fec7f7db8bb2e6ac45f43db7db0f63f32effaf7fd53c19ffe15e4f3c7b7f0695e3665f7237ae6dddf6ffff6ebfbb377f6e9f4e7febdff33fc9bededb53beeffff1b5b57f7ff639b7767597f63bc61bab5f79157fcfb5aebbaee7941eefcb1ff74c1d7b6ae1979ac8a1a1df9bd5abe05debcaa5d6afc7513d1eedf74569a657affac5fb212bbf6fbeaefb : Nat)

theorem tree_3_09_zero : tree_3_09.getBit 0 = true := by decide +kernel
theorem tree_3_09_cov : allCoverOdd tree_3_09 3 6037 3018 0 = true := by decide +kernel

def tree_3_10 : Residues := (0x177f95daf7ceb5ee617cf81eb7df73ff3ece6b6eb505bf7ffbefef3bdbf9dd5d93afd5fb95e4ff92ffeab7f5d19d5a5ffe3bc0feedebf4f9877bb6aff58ebefdf7f7f4f79fc6dff3d137d2e8bfddf6fc37f2faf6effbfaa96dfdbe4c97e5eb33f5136d79babe7a4ce9575ee73bbdc57fffcb247ae8c8ee7af9f0ab23beb3e3ad8b8779eca779ff7a56383ca9ddbe4769b7fcddd99fbbea7fbf9525b68691dd5f7e9d92ada3ff79bfdbb6ba273b2be9f68e7bfd43cbff624ceef3f874dfcded7f14d3aadf18cd3f7ee5ab64ecb97b5f6db9ffe077f1f2bed9b9f461b4d5c7adbf8b6dbfdcedf8de5f6bbfafe13656bc5ef5e9fbfe3a8e9ff5b2c4ff9afefdfff6aefbf9deeeffe64eff65fff3d7ffcfae5bb5bf5cafdfe1f39a6caf957e744c58febb77fbbfc9bc55b6f85fc6ce9b43eddffe1c475bbdbfdffddf3beef1aded8c62f7d7affa5b9a7fbfebcf62b6a1f4bcbc9edebff6affcc97bd9edf5fff337f236fcfbbbbdd9fbfdb17e7d69bdaf767cff3e39db6617ba2e317bedfb7de8c745de866db9c7cff3e6ef5bd96be7e8dbfdf9bbddddf3f6c4feccfffafb79bde933ff56ffd7b793d3d2f856d46f3d7fdfe59da5ff5ebef4631b7b58f77dcfbbffbfdbddae2387ffbb7c2d97363fa1f6daa3d93fddfeedd7f1a322e7ea9f53659cf87fbf53afdadda75f3ffebcfffa6ff7267ff777b9fdf756fffbf7f59ff234daff9715c7fdf97af7a3d6a6c87f5fdd6fa7b1fb73bfdb6d1fdb5e3ab2d862f9d9b7d4f8fee07ff9db6fade9d3726d5a77efcb318fb55cb28feb7b3fb2e1fcf773246ffd3c2bfde716f97d4dce45d6ddbfd9effc5b549b97efabb89616da4a9fdfe57ddf99bbb3fed96e27dbb953c1c6a5eff9ee5379ee1d1b5c7cd7dc4d50f9f5e7713175e24d3fffea3bddce77aea97325e7d5d9eb6c8afccd7a7e9327dbfb6955fdff76f5f4fec3f6fbbfd174bec8bcffb63f9ef2fefefbf7d71aff56ddee19f2fd7b77f03dc7ffa5ab98bafed57ff49ff27a9dfabf5c9babb9fdbdcf7f7dffefda0ad76d6737cffcefbed781f3e8677ad73ef5ba9fee9 : Nat)

theorem tree_3_10_zero : tree_3_10.getBit 0 = true := by decide +kernel
theorem tree_3_10_cov : allCoverOdd tree_3_10 3 6067 3033 0 = true := by decide +kernel

def tree_3_11 : Residues := (0x19ebbd23edf96dfeb7cdf9cfdffe97fdaff1f2e998b8b5df9ef66fe4e5d676eb3bfabde57a3edc7ebbcfb9deaf9fe23cfc26efa32636bff8655fcdfbd15b5f767373f95e7e1beebfd7f4ebc5fdaa9f4b7f9feb7d96efeb6d1dd0fc3fbbfedffa3a9bfb937767ef7c0fc4ad7dd7b3fd6eadb7d9ba5d38b05f63b85f4d8b9aee2c7edae997676fff7ffe837fbadaa5efb58f0f65bf66abcbf3f7667be77fc8dbed0eef67e2f7acaea7f7fd4fdffbffefbd11df5f7ef01b62e79893ff79cf7dc8bed23b845d5f17cfd5dfaee7ff72686f4ee5ac97ffdfaf7bfdfeb7c78c3d7e78ccafd73ffdcdbdfa33ec7b8dfa35f1dbf995c5a673fce9bb851febdaf9fbbe1ae93bffeba338fc3aeef737f47df7a67579cff5fbfbb7bedbff9ed9ce7379ebf7efe4dbbe1a605953cabfdeb77b1d5beb5ff3ef760c91cfff72f3d3a7a29fc6d38ebdf66e93ff9796af7dfff5cbfbfbe67abaedf429cf6b3d3fc182b8ffb5ef1c75de74bf7be6c3c75ef3f78ef6ddbd4b0de74bbf9ff39f9dff3f3f3fee7e73fe7f74b9ec34af6edbdc7bf3deb8f0d9f7bf4b9eeb8e3deb7fc75060ff2f35bce50bedd75799f7f7f4ebffefbd5a7a7ff25d9bef5c72d8fe517972f3d3bffce24c1bbdf3feb5f6ae37bb5eff54f2a681961f76c9fdfbf5e7b39ce6de7ff6df7b77f7ebfce7ab997bef8bfb3bddd70fc73175fff725d61f77e7d6f5fe287765cff39968ea67f6e3eb17ec778df317ef6cefff3afd4cc79faf0c78fb5feff7bd7efffa4d69dcbd8593bff9dd7eeafcfa3eae887712df44efbce7bff24679d1b603dfbebee22f7dfff7fefcaffbf95d4d7bd1f9bddc2df6c4ffb9f799bbf3f4f559bf69bc3c6b7de956d77fb05fffbffdb9ba65d6df8d1dd6746cbe8771be83472e9766fb6d5daff37aefad48fc0fbdf9bbb277f65717fedff77f0fc2ee2db5fdda6fb5fe7fb4be556fe8f5cbfaff5df61f9ea7f3b39bbeb6a2f7ecfea987ff5b19317dd90fcf11fe7d5ee77cf75f8edf17a9ef57f735db9ae9c9fd9bde7eeb474665d3e3fd6ffa5ffefce7ecfb5feda7edf12f75e7 : Nat)

theorem tree_3_11_zero : tree_3_11.getBit 0 = true := by decide +kernel
theorem tree_3_11_cov : allCoverOdd tree_3_11 3 6029 3014 0 = true := by decide +kernel

def tree_3_12 : Residues := (0x7de937bab4dd4e7ff5f3bff8ebefdf0d346fbf2feffdf637ed9fd51bd43d58ddfebb4ddbe574eff5fb76d7e59efeef1d33ee0f55ebf6bef6fef7ddb5ebffcad9bc96ffeb3f9fc0ffaae7bb65cb685bbaffafc5df27f77ef2b9fb69f7c9cca6fff8d7885d8ff3eaef75bfabeead9bdf379bc4e9ffffb076d7a19d5f79efa7ef6ef7675397b5bf9f6dd96bd5c6bc79c7befb7f3efadb4df9ff7db655a7fbf5fcfebfa1b46b6f3fed7634a16dceef49e7a7df4672be81defbfdedf9e7bd7c76fb879ccc4fbae9abca9cde7ea8767ff49dff7de5e1ba8ccfefb5a97b5bfc6fc8972cfe550f67bf64bf24db95b66f6fbdec4cbffee06fdafc629ecc9f3d3ec7cee599fbded24deadf7ad9f2b669ef98bb3b6b0eed71d7dbc7bb54be75befffb7b29ffb9d2ebbeeff7fd8fdb775543bb7a1f8d7cab947397ad8dbebf2b73c6ebe8f9c99abff7fbfce5a6e879f5bdce46f6bdbf3fb0eff69bd5c3b9efbaadd5ffef74d8c3be8197dfd9343dfe9dbf5fff52b7dae2dd7f3d2ebd79ffebedf6c72f3bfec7f07f83f8dff73d38dbedf5ffe7af5d2f3faed1d6fb52bffebf6e5fef0b26fefa605f70c6cbbdffeaed577de770eaf65bfdc37f3f6f5bd89cef6be785d969cff7fbff5664e7c5f5d8f3b53f5f6c6d7a738a754fac7e17b770aabbb6fc6ffbfddf75d2e77fe537b7ffdf6b9f4ab778f6fae3addc35b737467de59b53e6d7bed5ec92def7e669dcf8df2f3e4cde518fd6fd81dfff4c8def7dbd9b6a76c93f49bf79bc2a9fcd3a44fd8ff6b7a56b7dfccc5761e9efbfee4bff9b855f9ece54f565d77c8cce7877db8faf79e7edeff7dee05f5398bef979e4bddceda14b1badff3db58b617f5fcfebf7f96a9b6fbfe7ecb6d7df3fb7df78e78f58eaf5a6edbe7f6b7a72b9bbddbdf97de7beae617adb837fffe5c8f67b3ef66d5df57f6bbdd5f3fc6e847ac7ffd94ce4fbe5b7e753dfbbf93ee8fd7fd77685b4e9b779d57fc0fe7f35ffda4f66d4fff5eb6efbdfdbdf5bf5eabc1df32e3ddfde69fadbb7ebfdcba9f6ecb75feec6af0af62afe6dfb1beffdfd3f7d8b2c3efdf5c7ff73ebff9caecb577b25ef9 : Nat)

theorem tree_3_12_zero : tree_3_12.getBit 0 = true := by decide +kernel
theorem tree_3_12_cov : allCoverOdd tree_3_12 3 6173 3086 0 = true := by decide +kernel

def tree_3_13 : Residues := (0xfbeedbfff4fd97f5774eefe7f4f9def53f9faf5d16afeaf285e2a7b56fbf7fbf8e86db7fddbeef4f9edf8f3e4f93a9c695fb267372eb67def62ae2fe76bebbbf3fc22fb7d01a69f31bfeaadff71feb7db14cf3ffff7be6fcfbfb7c47f37ff875efc7be7ffbb24d7ff56c655fdfea7e6aa3c5df4fdd35cf3f3f5bfecffbff5edb9fff5d73fa74f76761dbb7f5fd73d1d7fbfbbde5e65bfa7e77d8fddbdf358fcebd198fdf7ef4bb7dbbd5ffffbffec968d5ababae99ccd6f643ff16fcef6ff3ade8cbfe70a7c8a9d9b46aaedb3b5db9ae78abbe1f1f77faecfba971dcb70d7df97cca7eafdd2dfb979f94e63a64377d323bf79eb7dbfad49a2af93258bfaffafffff3d4426dfbdadad56f9bf1b8ff3dbff2ff33f5edb52fff94ea2b4eff38df7ca7dddbab88fa7b27fd4afd5b7df8fb7c1fc1e47ccfa7ba82246ddbfdbeb1b7be4aaff569ecdfdddbe1dbeadbbbeb21ffaf9f5e95dce7d72605f367b13e5b77e8fffaff2b657d869f33e5b6f4effd9b8cbd73f72957fdda0a3fdabed43fff0adf56ff1416effaa53bf3af4c766ffdcbdb69f33e586fa9b53fd7ffc5fbb69f2379b3e8193af9ceea5ebe7d7fe135f776d5f6e1f6eefecde5abfd549f7b635f6ff6ed891057797ccf89e0fe0fb7c7efb6afd4aff93797c47576eef94fbec73fdcb515ca7ffd2b6debf33fd3ff6f3fc763f67daad6d6f7ed908af3ffffd7fd7f469327d5164ad7f6fb5e7bf7132fbb099719ca7e7a77ed2efd5f94cfa7efac3b4ee3a577cdd7fbbe3e1f75479d676eb736dd558b66e544f9439ff4c5ed73fdbdcfda3ff09bdacce65d75756ac5a4dfff7fffeaf76fb74bdfbefc662f5cfc6b3ef6efc6fb9f97f699e9ef77f7fae2f3afebfb76e1b9bbcb97f3aebffe76debff7fcdff6bf3f3ceb2efcbee8f1559f95fefea98dabffac9377ff9f78fdeb87ffb3f88fb7f7cfd9f7bffff3cca36fb5fe3bfed55ff633e59602fb7d10ff3f775f5b9fd1d51bdef9b5d3b39937ea58e5727c9f3c7ede7cbddf6effb6d85c7f7fbf7dab7951e853d5fd5a2ebd7e7f2bdee7cbf9fddcbbabfa6fcbfff6ddf7d : Nat)

theorem tree_3_13_zero : tree_3_13.getBit 0 = true := by decide +kernel
theorem tree_3_13_cov : allCoverOdd tree_3_13 3 6101 3050 0 = true := by decide +kernel

def tree_3_14 : Residues := (0x13a7dff5ccebfaebbfff55b7d698ddbda7dedfada241dc56bddabd6fafd7dde508f5c4b156d45adebfdcec7c795c29ed6b58ff4de1ccf52fedcf8692b291cbe7f76e7297cbc3feb9d7ddfbf5373efd7757ede73573bd5ff7ed2fafda77537abe37f5f74f6fe659ffbe9fb78f73fecfe8b2bae429f6e5befffc1ff6eaffd767fab3f7efcbcca7ffd7ebbc0efee44df5fe7f5c9fe89fdff3aff2dd75c7e07d664dde96d278ae687fffffe5da89fdfcdff4fff7536f6bfdf74ffaeb7df3f47d7ecbea99ffffbb7effc4dd9337bd1fd9f6b7638cadfdd5bdefb74d86c1f9fecfb3fd433fe7793c3bfedffdf4e7ffcbe3ce1ee137c9b1bd53fd77ffa74dedf75a7dbbbfdd1beffa0defeff7fbd5635797e94f7bef78d39fef8da6c3192645e5df7efc39adfdfbc9bbd776a7ca3b313b52ee75fddf5eec258539cfcdbbbe0d1aabf99e23efeba5ea5ac25aff535db9d7cfbb6bbe5ef8fb754bc3d9fcbf56afe486e53a3aebfde820effd96f53b34ffffdfa9ddfce5bffbb429fdd0bd77b8f5bf52f71ff5dff6fe73e1f39fdbfeebfe3bd2bf6bc77baf42efe50b77ff69cfeee57effffcb372bda6ffdc105eff5d71729d849fd5abf4fe6f0f4abb7c7de9f75b77cfae76eb2bfd690d695e975fdf11e67f5562c1f776cfce728690ddebeefeb9dd2b7233714f95bbaf764f7efed670fdfbee9e8992630d96c7dfe72c7bdf7bca5fa7ab1aaf7fbfdfdec17fdf62eff776f96bbedecb97ffbaff2af6364fb21de1cf1f4fff9cbeffedff70f27b9ff30aff37cdfe7e0d86cbb7def6aefed4c71bb5be6fe2f7b326ec8ffdfb77fffe655f4dfaf8bf3efb5d7fcbbeff5bdb2bbffcbfecfefe456e9ffffff859d4792da5eec99af81f8ebaed3fd73fefe45fe4ebf9febec89dfdc0f75fafff94cf4fdfbf357f9baffd5dbfe0fffdf69dbe509d75345fcdff3bc7b7e5f7fe699fdbcbbebfb1f57b2bb96fd7d2dfbfeaf73ab39edfabbafdf3b2bf7eefae75ff0f4fa539dbbf9f4e25352587cedfd2bcce1ecbfc6b5ade50ea78f8dceff5ed68adaa348ebc429eefafd7daf56ef5a8ee0916d7edef96f6ec65afb6abfff75d7f5ccebfef973 : Nat)

theorem tree_3_14_zero : tree_3_14.getBit 0 = true := by decide +kernel
theorem tree_3_14_cov : allCoverOdd tree_3_14 3 6229 3114 0 = true := by decide +kernel

def tree_3_15 : Residues := (0xdbc6c7cf7dc937f3d6fffcdf6df3cae969efbbd94df22cee54eee03d25f6beadbbcb9315dbcfe8dcfc7eebf5ccbf4fefeff5ffcfebbfdd3d7c7e78fd5bfdbf1bcfb6dbb7f3ec73adb27c6974fbbadeebe83abecfebfdeafce47ff8aafe9ef9bf44f8bbdc4bb35a7ebfaa8e1f98bdef64bd1847f7bd39591f81fe435a5a1bff5fb6bfed5ff99364fbf37ded4d73efffe13c6afcfaf7b97da73eccc3b9f76dfafd3b073cac7f3215e0ff76f47fb5ffbb17ffef4bfffbadae66c66cffddffe4ffffdf2f477724ef5eb7f7ef32df8ff7e4fbe52df17d8febbe7afae727cbbefb11aaacffff7df779bdd0f2f3ddb7dd3ffdfe768ffcff435f7cafee9cfb577afcd7ae6fdb8ff7e1f7d34367dd66dfad67bab55fa35d5cfbc63ddd1c7dbdb7edd232ae7774825ffb6df9185bb9afafcefdf7fbd9cdfb4fc9619775d3fb663de3703bfd335b52f37af7392a7c7f79fadc5de5dbbdf2ffebfae7a5e879ecbf9677c3efb7dbff37eb9eb3d96dd1b7546ff3c37f1fe6556f7de9ededdee6cf9d77bd2659eb45e9f3aedccb9d7bdafc7bfbf770f06d12d22d83c3bbf7f78fd6f7ae74cedd73e5e8b5e6992f7bae7cd9deedede5efbdaa99fe3fb0f3fd8abb62eda6f35e75fb3ff6fb7df0fb9a7f4de785e979d7f5ffd3ef76e9ee8ed7e7bf8f95273bd7b3d2b6b32ff703b1ef19b7f2ebba61a4fcb7ece6f7fbefdcfd7d67768627edb7fe904bbb9d5312edfb6f6f8e2eef18f7ceaeb17eab5779ad7ed9aef9b0b2fbe1fbfc76fd9d7acfd7bab7ce5dfd4fbeb0bfcffc5b9fefff2efb6ef3d3c2ef67bbefbfffcd556237df74f939d7d79f75fc6fa3ed29f7c9fbfc7ed33dfbfb5ebdc93bb8bd3effffc9ffeeffcd98d99d6d77fff4bdfffa377feb7f8bdbbfc1ea133f8d4f38372fd7edbbe770ccdf396fa77bd7cfd58f21fffdf3acadefb3f7c9b267feadff5b7ebff61696b09fe07e26a72f7bf8862f49bdef467e1c557f5f96b3748ef747c8bf67de5fd547ff89cfd5eff5fcdf5705f5ded777cba58f936d738df3fb76db7cf63f6ff6afc79f8faf2eff75fcffebfdfdfcbf4cebf5df8fcec5fcf6ea3274f76d5f5be92f01ddca9dcd13eca6f77de5a5d4f3edbecfffdaf3fb24efbcf8d8f6d : Nat)

theorem tree_3_15_zero : tree_3_15.getBit 0 = true := by decide +kernel
theorem tree_3_15_cov : allCoverOdd tree_3_15 3 6421 3210 0 = true := by decide +kernel

def tree_3_16 : Residues := (0x5ff0f8cc5efdf5afc3efb93ff37ddbc9fe677f7c0b64fdd6b3eb3f0f4ff6a757bfed9db9ed8de7b8d9acf71f4a4fddfaffdb496f3bffee7e857acac38ed71fb78fe6da8fffd75d7d47b99f75a7ecf0d9effafd751db7faae4fb0b5bc926edefb5e2ebaff667175dd643f8966f9ddf8fffa699ecb74d987b5ba6efdafcdb3a4fdffeb9fdebd53ff9698bdbf29ff1c35eeba9fa777af7fa78de85ddd0f1472d7f6cbb5ef7dfeb7f97b88feb7c7dff77cb7fcba7e2d8d36fc3d67bf7af3762b8cdb90f7f3ff9565aefef7fd3fafdf7f2bdfdfd7857efffe8fbfc9f7de6fb34ae64b9ffefdec32e1f9f94dba5b7b8f5f652ffdee9fcb5ee767b94edbfdaefdda3b1373765bfe215fb6ebd76eafafb73c96ee87c7fdcad599efbadcee2f3bcffa235b6b992cfdb5de5c5ef82eb76dbef7b7dbbf3f37fbbdfe8feffcdade2b6c8ecbe91fbdf7ae7c7a1e614f177fceb7dcebbb4feb8bddd9fbddd73e4f1f4e46fb9dc9feecd7b5f777ebdef77bd459782f7f7b5df7969949e6976fd9eabd17fed57ef83c9cebffd7393c1f7eab7fe8bd579bf6e967929969efbadefef41e9a2bdeef7bd7eeefadeb377f93b9df6272f8f27cebbbdf9bbbd1d7f2ddd73bed73fee8f286785e3e75efbdf897d37136d47b5b3ff7f17fbddfecfcfddbedef7db6ed741f7a3a7badbf3499d6dac45ff3dcf4773b5df799ab53bfe3e177693cedf5f576ebd76dfa847fda6ecec8dc5bbf75bfdb729de6e77ad3f977bff4a6faf1deda5db29f9f874c37bf7ff9d26752cdf67bef93fdf17fff7ea1ebfbfbd4fefbf5fcbfef7f75a6a9ffcfef09db31d46ecf5efde6bc3f6cb1b47e5d3fed3eeffbe3ed7f11de9fed7fbef7add36feb4e28f0bbba17b1e5fef5eee5f95d77ac38ff94fdbd1969ffcabd7bf9d7ffbf25cdb3f5bf765dade19b2ed379965fff1fbb9f6691fc26bbae8e66ff5d747adf7b76493dad0df2755fedb8aebf5ff79b0f37e5aef99de2bebaebfff15b67f1edf8eb71c3535ea17e77ffdcf692dbff5fbbf252f8ef359b1de7b1b79db9b7fdeae56ff2f0fcd7cd6bbf26d03efee67f93dbbecffc9df7c3f5afbf7a331f0ffb : Nat)

theorem tree_3_16_zero : tree_3_16.getBit 0 = true := by decide +kernel
theorem tree_3_16_cov : allCoverOdd tree_3_16 3 6199 3099 0 = true := by decide +kernel

def checks_3 : List (ℕ × Residues) :=
  [(6047, tree_3_00), (6011, tree_3_01), (6053, tree_3_02), (6091, tree_3_03), (6073, tree_3_04), (6089, tree_3_05), (6043, tree_3_06), (6007, tree_3_07), (6079, tree_3_08), (6037, tree_3_09), (6067, tree_3_10), (6029, tree_3_11), (6173, tree_3_12), (6101, tree_3_13), (6229, tree_3_14), (6421, tree_3_15), (6199, tree_3_16)]

theorem pass_3_ok : filterTreePassMulti 22548517238719239140584387372066529690057547337706139825583053029 checks_3 5999 2 1 [] = [3, 4, 5, 6] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

def tree_6_00 : Residues := (0xb50e865127632b202ca9615a06e116521d94350b8b30b8aced655d398b7408d102da6fd0644d483460d8355b458c6155b30c00d13e204f00b800cceaf27288a235c356d5cc49cb419d288959222a8f0a45c7084c4442c20903b06a05e87b51da6cf0900ea322819b1c1c038d0b9bd442816418015ec825ed0201844c0ab60b81581879d0d6423822c3a60480839120900c151f868b1a248485add888939b9d410499234808e22ab916003a239622d618898e691010a54256408813429495235af0db3c51970681a585a5a92a8a26c68f4b054051243582c63c21a106e68620145b8f435e8081f140cc0d5dd4e3d4cdcf25b281a050a101252906fd5118c684c104c909541100c820aa10e5850629910544a6f2d33a74519701e525f080b476c034a82c1961a682a4165503236034582003451057e32dd88061480640c5884d45e5644e06330410217125841c8680c0307e4610884a2a4e602224790ab80452d791502745a519647702936860021f7476b24125ea7baf1eea2886096ccd421a4227809e003aa10030091a43018c4a85e5708703e0b245117edf7f32d3f68db5331b061150f036111180aac3d1a000ae4ba4200bcf88223c45a86ca1033146170832b95143ad04a678b444116009710792b075d036da05c8418010f4218e47c8df123c43658d8d412d41d22262c4cc0c05dcc11c04a6dad7c21b2084390c82cc666290e0020e08805f908db8b42c9087601a018fb26904a62e0aa2542443218e3712a4d80c983908476b47909799d4e4b04f0d5d8e2a31080d02a1ce73908acd3f6934e50578aa02b84b028427464158e612294044b3228c4003e81c811b0002de924784034831f07188ab1854801a20dd9edd65839d936937019903a3a20a82e0c10c315059a0a40bcc3101a9110cc107b86e921b0260833281cc821e83c0e312e8c123180436d1d32a268958a01016473304a00016a4b64a3605dcb0c8aab4b22a608e02a9289c73a93d94b802a40f832f5026c4004006a8ee70ccec59ed8c4e39f5267194ab412c43053d06efd403032abc71560a5cfc10e9 : Nat)

theorem tree_6_00_zero : tree_6_00.getBit 0 = true := by decide +kernel
theorem tree_6_00_cov : allCoverEven tree_6_00 6 6089 3042 0 = true := by decide +kernel

def tree_6_01 : Residues := (0x2418cd151478405778039acc0275da6e9ac1a576147f0005a0a207d4a3868aa084ba288000c9a6042c8dfb516535829621c45d173010900094041221dd4e02805785ff966375a944a24520d545548000d1cc82d46eb03863a2cbe50074abeb454f002d2b8282953bb67bd622011c40fd51411a224e96907f54280f8138e0d467892b0e4df550fb946289c03a19b50a0108ab96a58842c42082cb438f947949d610d0d167141450812606485bf8f088684e04903f12c38a5210804b28178814501a25be7220ec02d888182c824b601f002a04f2a4a4cd4a00531b060a42a43f0821340470f1bffa25656d53a38c22633392d88437926c96fae40d46346812165aa2668eed3fb0d0e042294750377115ac408b860308f016f8d0134469d10c503d07546410764c60887868443ca0ca10e1fa2c2654828e87ba02a45bf0e878e412bd5017cd931859207218141afac5929954236a68ce4081c2ac0cc2a04905b0f0ad0474139091f09438036e23611235bec8783cf812454a8442059191fa1c1e850801a13863048186202504942084bc2bb611e418ab814bc3da765c796601020b1240b1d6b9904982613ff97680f31869449445dca184d0dd077a6aaac1a21c282080b236294908cf4272e145676424848a0db5425d364131e0a86d436a03ab2088715a61aa683c82080f98918aa9ccd393f543155f01e81580041916241ad9023a260a820870f85c356c5c40021030c845f4b98a92ca500a76f12364918aae48d34e2301944e42e2152c8a0094a6a3c268cc7d286c2a80410070d547ce52088709002820438431c52292018080e8d080211a63f422424140ea06260c582211c7144162092f98329864dec636012004514314b2ea04604000714e8e859608c13950850724aa042285efc2a1146c13e7500641941ee061195c201487c2bc07e643bc7258d00511ba5a85466248a14aaf63488e83a147591776a030a1e5a83c30c1091918000e8a80cd7ba4582e08287cbcf37f16f9a4310c23f49c62132108a0fa607721c90c014f0930344650094ce334928743624d007bad : Nat)

theorem tree_6_01_zero : tree_6_01.getBit 0 = true := by decide +kernel
theorem tree_6_01_cov : allCoverEven tree_6_01 6 6079 3037 0 = true := by decide +kernel

def tree_6_02 : Residues := (0x8991055527821c2f8099970bf11a12511f68e103ca7a55450201f12593a3b408e39910b257a641224c0b43f372422501e0b53655976745aa2a629dc2383b3086290451353c5884d2e2c762362c18032864800d2603819ac9ced7030690075894f0992952c42e10a3690389085a1cd682046f231038c00a4cc137a034c17bbc10d25546d93d6e4a8e100116012cb762871adb09120054235c95983804355716f4c062cb284b30c346ae175229441a55906f8b0029080895108d30c99668b1f32497200a0ae2820892598f1a2c272219418b520218a82025c5313c3241a0c71cd2c1d01b8779a79c02678149184a08bb53648e1100a9685641a8cd1a6980bb6030faa0ac5506de44128060250052dbc8462484243819482c881176ecf441e7a8348a1671c69521441e62350871d3a1d2aeb40202a8c1d1202101803462d821c42e40c33458514c4100c41bbf2023421528ee43a5cb5e015a8c484a06159ad560e209240f9eaa7513ac207abb5259ce3191c4504826526c432110d4211037035cc3b8799f214941170cab120020bb084463dd8c1143c101171b5012c0e01002ec49852062a67d0b232a5d0f055572b02a6f0a450ad025129a550547689364dda054cf9d432da40da10c10903c75768ce92043ca84a21e730176af14ec7568302991a51105b24ae38c5c1acdd06ee0df609ba853c17926020808340577202865e486450d02c10052785f5741ad018011194c94c41c8a511966128500d347400ad080de6e01a6cc432e49f5d450ad778aa022a60a401d4804cc3b2083bb722866a970514f5bc26b2811f0065401458deae032ba62a2ee260438236c4010ac948ee63d1834885989a70303a08338aac0b4c3580aab7140700804088201127a45444e7a42e124740469aa38b94d01279025508a852a0e4af614fe1f209bf020c0e261720bd62048cbd416359cc0904294b28a481080096a020ca8a4b5010817322c9f2613aa05d88c00dc632499e5614c7b6a4159151ce59bf74412084d03e00800e6bc5ca40e80cc2031c4505c22081db05210121 : Nat)

theorem tree_6_02_zero : tree_6_02.getBit 0 = true := by decide +kernel
theorem tree_6_02_cov : allCoverEven tree_6_02 6 6029 3012 0 = true := by decide +kernel

def tree_6_03 : Residues := (0x2c9af11b6260b179209f408018310a0a3c4b685d042c056d0580ca2353fbb6317128c8c91002b211ac160681ff062d40c29480c62044d8c24ff0e661364a04fa40f1760b3e486d3ba8e30b7a7250e71d158a4a636495b13a202082a4fa0e44a8291bb48b4105d466553692b0542185c4007020500204727815128982b850d0c14938416ee409827e21407f140552e4e05c0191d08b607d58522e15c16202229c107456d4ba885c05c07beda72676a5f30c4451523666c0fc842065852cc0f10ec0f21014f30ab622269a89acc710d91044982855448572dca20d33105212601c456d71ba09440549c6ee32ac04fe083e513e29d982a10130f91e6844170f0133b31df081246128801a30149734000e89d19511d0a960561c1788408407ca94fce26e70f32521642543d06485924e01948028428a0f881d42013a43c7a7b214596034a0a8827100524524ec904c2a8827816792c764a5afa6a8ff51624d469a6d38cf8c7240c136d602903a44e10d4a120a3a40105a8cf8504a00bc148b6f8b009a422562a00268828c6631982702e21688c9028a1901334036b77d600acda4260008a106231a426dee3e2aa19abd2ff1c1942a7053015100184d87aabcf69455b28a655a564ec0815755e41269d2e09b0497200aad910142b04b1b2302e31a2c6ce2b0b0eb090f68348c8e821b85110c02086ddf116c418222a6891424bc12c23878b10e090182b906d3242656de2eb9d40114902098aa8f275c72298f99901a60bbc30b9b0d402410842c80a269942048e8260901400000abc00c10c1e6a728f17a0a610044da13df63c69b3450f60092684c4e50941d640122b8cccd4fb3dc12900c318d65d417912948d4e572339e8ca240282a112aa76a082e785086a6339852c6146a09a13588e90140080c9aba72cedd4e5445a113980549ea89220622f69de02bf51609a0cfb410b4f042a0fa400a55c637833935008c05e14ca5b7025170848b50625a0401c015150083f825305764ba86683207e84441038730b20084d33be10f8e34f3e0a9b80d02403 : Nat)

theorem tree_6_03_zero : tree_6_03.getBit 0 = true := by decide +kernel
theorem tree_6_03_cov : allCoverEven tree_6_03 6 6007 3001 0 = true := by decide +kernel

def tree_6_04 : Residues := (0x4961818e4e71bca22104891367991047a44249de0115c1cb8192b7744a4ce3992934cd103007873a8284158a901713416904a028f1f0a02b788cc100b6046802ca13aa04f42813461f9cd432d258858085c26934900a6636a9180689e0c996c2628915e49c1ac86c2eecc2901d47c2a5327418f92dbc40305a15a2035571581210b8473ab904a940c997520dcc2d4839d02c5613520095962a1a989bc7dfa8b0c4974e8a2c0e9c84063a04f25b1b45631aee61b36882617266a510409422184379138016ae074c8428cd06ac06b214885ce77341382dc0248173aa2230705484daf89a736b201dc80460e604ab945116aa30e4e40f4145ce91ec3452080a90b17bc1e91585b68000b0d66e91183ec28a17282ac8c708c0c0110e2c5699408596b96920050c28155f732acd02c0352a8115230296162a0110a2c44742c63ef502a239b4db4e60caf66334e870fce488296eb7c64873881326606c62049ee0c6c171180689c18a92002b189344001330100c793242cc8704130820bc6fb4b1a7045e0a983abbe880180386a26b7813b83a0fc7222089e48082894328b341a1e284616c127908605600e088c05c7839a0390780687c31c111a08e4036a201e29336a772022488e10592029030aff224b841514c5ce5d2a42eae81a4f265e61900841b5492ed860592479a3c91912d00dba09e2d07b2489bcceb4013200f9b39496a988f1149b8c625e94a266c7ea146c31141ab3aaa64c8066c015abdd1f43161a157d40a8d1de5acd83113d5208814acc1e0e259001a90190504c446a60df7982842b314180508c9734580a86191ce6355f3b700108038860eaa45588a7d210eb81ae08880c842acc33736eec41037b8140702d9241b5a748b9c20ca4a098e0bc2d3e60a181d332f8a4843408a4bc4428cc878d552c918bac0b8eb4251c014a0f117f19ca8a0526a9f3c442844629476180010784463e53601c6bc2e09c47401262c510db46ae45ad812724881280441806c9b36190072ce61a42160f1203d884642b02f030168d5e3ca2778247b8003410a48265d : Nat)

theorem tree_6_04_zero : tree_6_04.getBit 0 = true := by decide +kernel
theorem tree_6_04_cov : allCoverEven tree_6_04 6 6047 3021 0 = true := by decide +kernel

def tree_6_05 : Residues := (0xe03190b8c67d121466b47598c28e4109102536f531a01360779820a195f80c513004e5800cc28c4b0c791cd18097ce0c005a389a93492c1023304083159a80334b14a2684d091608590496115591a6ca1249075420d8c915666d682801c240a620cafe8728c42c8406c8c0f088087aa71658230c4bb75532fdd610602a12848c92f898daa170d19cb55e342cd107c2456e25a4d245021089c18ea06f8498000880408e015a62caa8058d40ea1929f24298c54911e24062c41ac89a8f631000472b28950cd22038a107f2e0a2899302aaca3118018562dd1f81aad7840618cf17c91812379413cfaa5844917b8355a9cf0071de5f05a7c276a5ac8d8446a044215e464905c1001667d23c918066b8e26864041a29da05886302c20e343e03ce00e08cb0bce6e567825e781203c9890f99e88004a41c812a021fa42c5228ec53880b84a34763b4408ca46af70352b02e19882c133108d447900bacc9a7c890487422ba48860c04659901b019c1090506285220b81918fe289fe1980a202b63792826dce06883b093089c91790ed25e0e5e851e00ee8058a650e48dff899092402d0a86c980270a1a6102210d28304d430500c5fb120d52084240a0acea474df6aa1646112101a349042b50826037c9869a5c2e2208950833417ab8889020311c8207c2b39632a545b3033558b29e391dc95b14141c6086416e08bbd1da54332a820004447c80b388649a982f8a8a410737fa04902010009ce0d96881140784f9c689f8a80cd5901cc2241a98cd2a5620a873a1150481e60331ff80e02cd719a514b0137030e2409a065400b336b8f961f1a25e5781315b339c98a42101685107d63020006714d6e58234140171820efb01c41c04f23e8049e4d830ad62195018109a1670f766b4f2921d6d5058c6d042e014110f3befe4a9f3a68a0dfcfee830118cb0c8d851231a4155a309101024c93290c6b93a8e0401dc54f53ac394620676ec81ac121312218648c88da1250c4d230b598002c9ec1440c2108b802228507b0ab948898d20513080625951219275 : Nat)

theorem tree_6_05_zero : tree_6_05.getBit 0 = true := by decide +kernel
theorem tree_6_05_cov : allCoverEven tree_6_05 6 6011 3003 0 = true := by decide +kernel

def tree_6_06 : Residues := (0x294aae35bd4440a704142f158701360e708c05663c6b9000ae12c0261f4fd018680802aeed6840c503fa2a5a59d4042e654a2db9ab5ef4976078c640966606192171e2833286348613070ea890aa0667a46ca2946800218bcca4e5693ad5450142c495579259a0018710600000c4f46d4779c1ca4e0542071118a683c04aa003206660ccb4cc06703496b907c15a661e9026b1056e2e214139a1460a62cc9d820d881c487df3bf8364cd1814516f196004251b3c64383242fc79080a0309da19580927071108906f639f85e0e0160a050477840d5c2c350e698060d4013129eca82a9010dac88dcc01fc091ce4cf9aad4144885140630436d0e08e12170c21625abc60112ceea610b828b6b0237918549b3084008e9b93202784b2004fa4a3343d5772a3d2b28ee9828801a34c49207e9411d62d4c2340fc5930d3b84074092ab4620b3672814984c11c95506a880249241271f62d1054e32d10313919c8823752c5931940842f04188ab0a142b249a1b88454157678cc14141f8418002c30fd1430f2330450e3742eb8491681c021cd1c144f108018822d40880bd014d034230069146fc40b22a2a11556977830008c1242d98220c42ba8c138a78540a11a9a17e61bc8a542430714064ae1266f00c125e85ee9b931d83378d2040860f8108a44a23e76d69a3d63d25219376019b968a24e32aa11d19a80059c2d701d1005925c24383a0008b44c11991326050a2d543e08e38928d8e24e887b18c8bc8507931a1ab6053cc101a2a98d28029ab17372dddca1461205dca01bd8a799418d4d548b02008ca1896105141b30a581b336094d74112a3c8a8670c8228ad284fefb39226f063c08411c5e767e406807d8b1b22521a520b250f09182429dd0cc230f8240b88b25adabfcb19704105dd26c1692203120130a257b195c553c687b8dbf20fcb2522e159e84ba335fac1191333c04045d13e0d095889856dc0d200b4cca1721887382a0b4e9c211d5a4556c114713316198a70467220cdd3b26e2139aa03b18439a4a23380f45e3c3e09a6160b8108a15709000896c3788679 : Nat)

theorem tree_6_06_zero : tree_6_06.getBit 0 = true := by decide +kernel
theorem tree_6_06_cov : allCoverEven tree_6_06 6 6101 3048 0 = true := by decide +kernel

def tree_6_07 : Residues := (0x4b87d010e1de08808650e6edc01462c55429046624128418b84a9b120c04ff4a468ad2041ea8a960b32b3434cf3405c1bb82662204aa96203818210169a2eb409f26c2ef52098b101454628c8395b68000e5180804d0e45070264011a4a2069ef4548e046471a1d70b14b992ad95802c2630ac161a09240749b3d0a6923e9826bc5414ce141265510001497ff00c15195085c80f258346bc232ec82c883bd25c84900b03cab38bc29005c2e886253ad801a960fa0aa19dab080925288c05f08b08e9e02a5704e4006db1623ea8d1451d2e33097ea85f9d10daa032d064828082cebba1099cdcf692e4638a40d183d9e0600aaf1e0142b1084d426e201f0b4922018105fcc24e629068a91ef624f774332809348949bf364030198d00d46a2bfe0e082d102464034b741608a591a851138240f8dd306ae39462000404319038112018d034954b2aa0020811b83e308510004f7d200814fbc51c103d9f488a3689b14735247e2a0a94180dc6b40c072d61a4c2a99a6c60bc417ec204df2da012460832a78195cac86113a101cc7611456307502848e15e062cd36ca500027000075c02030b4052a10d08045a051f0ae1950604010116923f44a2fc0175a1637a157e2a5f1892c55421b5a717c83143cdd88527b9c83804a52a0fa29428b80904192d305479030956e875ad29154df701f6c0e334040d93256493480dcd9050408a6a48341c3122b2e8f1580106a82400869143253a3123a88eb3001cbc0ebfcbe394c60459b2c51169ac60c2c08282545c81dfe1fa8600c02201c28626ca8a80fb2f06a612d80d304ed1d0da211b56b71a03cc880eb044a24a0802b62e7756628c4a2006631500c3748bd0cb40c02f84f218bfa8b101ea01ad624203db0db0384406377699214ec04711326d8905d423ad81b8c808f3905cfe5346495bd1802c578bd0949141004893b3923874fd040fe49572e40e3e10681e7ef119a28071d125a35b04554458a0b41469100478226ac0800024a49d7401cc8491277ad807061421e1bb4a88ae1000c0d1c0dd4210ec0296c83 : Nat)

theorem tree_6_07_zero : tree_6_07.getBit 0 = true := by decide +kernel
theorem tree_6_07_cov : allCoverEven tree_6_07 6 6043 3019 0 = true := by decide +kernel

def checks_6 : List (ℕ × Residues) :=
  [(6089, tree_6_00), (6079, tree_6_01), (6029, tree_6_02), (6007, tree_6_03), (6047, tree_6_04), (6011, tree_6_05), (6101, tree_6_06), (6043, tree_6_07)]

theorem pass_6_ok : filterTreePassMulti 1796475708124498360751605374983 checks_6 5999 2 1 [] = [6, 7] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

def tree_9_00 : Residues := (0x7ec6dddff79f0a1a33dabb904defda90b7fe72749ba39703d6867c3e9d3b4f7dfa58faee7ceded7ddf2125b7cef6749f594ffd275fe5bf34b2d71176f73b815feb65a1bd98edffefa7b96d4ed5fa1f1d8ba3c52fee65abdcd72f29e9e2e5edd56bf971fdfdddb5a1affeca9e770e9bdff7fecf4463f1d7fecb6ebb1754b7f94fde24d9c9f35cc75d8b959f7326cde279535723b7fd7a709e98effa450ef5f1db13f19797ff497dc8dff0948ef4cdb76fe5957cf3447fed22fdf01fd8899083adac3c7eff313fe1bee758cffff997f34ab7f46335edf349e95f975f735fae71ef72dd1df3b759f7a0e3bfa3fb3f5f1f6f7b5a7b7f6fc1ff8b5eaaf937e51bde6a3fd773da0ff7ee6663ae2bffdfd4d31ff65d6d69df18b86bfbf3bbee3cca2b26620ee74773d9d7dce1de98e3bfeda77216cfbfc6b579f5f7cbbb9f2a711fe59e8feea4dbdaa29bcf9dedfbc26f993763f6ccfef7ffbffff5f7ffda8fa45f4f4ffe4fe747d062e916edeff57ed7e13cbd6e87f6bd1f1460b6ccdb418a3e2f5bf85daf4f21fadfabfdedda25d182f8b9fc9ffcbcbe897c56fffbebffff7ffbdfccdbf1bb267d90f7edee7cf65156f6c95dfc5e69fe23953e7774fbebe7ab58ff7cda13b96dff71c65ee1cefae6f3b8b9dc11993514cf1df773f7f587463ee5adae9bfe32cafefff51d71999dfbfc16f3baff159ef629fb27d55eb47fe0fdbfb796b7bdbe3ebf37f17f71c17be6bb73ee2ed3bde39d7eb3beba7ea5e4b3edeb318bfb54b3fa67fffcc6b9df61ff233fdf8f0d6d70426446fe03efd12dff88b3cfaa69fdbb6ccbdc4a43fec4efa4bffa7a63f236e3ebdc2897fdc65e4397affb713ab2a791ecd933be6a746eb8ceb3e4e6c91efca7fb4aba375db4dffae3f188bcdffbfef65c3b9e54dffd616b6eefefe3a7f5aaede9d1e5e53d3acef5699dfd28f1746e3e17eadcada7797dffedc66f6169b5fea0773bdba23ad34b3f69feb92ffca6be4b9bdcfb69213eefadedcf9dd7c697efbcb72e5f0f985af03a71764b939ffb4256fdec827756f316143e7bfeeed8df9 : Nat)

theorem tree_9_00_zero : tree_9_00.getBit 0 = true := by decide +kernel
theorem tree_9_00_cov : allCoverOdd tree_9_00 9 6029 3011 0 = true := by decide +kernel

def tree_9_01 : Residues := (0x6d6fbd5e9de5f7f8b73ffb4c81b3cff61ed176e2edddcaf1df1d8ff76d64174bf3b7dfdfee4febf24f6f11ab6defb5fbfcef7fdedf3573c7d5bd63c75f67abc7579ccff09af54f6fcd5f3af6bdb7ae5ba7afbfed480dfb84fff7ff7facafa4975d7fb1fd5adb9e3c65ef03b9fe4e9d67e5ef4a73735ef3bb76ac453eb72fbd69df7fac3f9fdbd1cd934aeef208f6ff47902fcfede7c67f8bda56568f82ff4fc6ff72f1cdb400eb3f7eced655765935a317fb3a0c7a8fafeac79e17c09f937df43ecfdf75ec5be5f2e3a6a7a19d7a6c5c13f9f3f3277f16bde45973baf26bd3f0efed782dcf39fae3c4e75e9e5af6f877d7f5e974fc43079bd7dadbd67f4fee5b35f5fedf6882f898994f37f923238dbe2bfbbecb2fba807468f8e87dd52cfbf7579e8e6d4fa3df6fa51bb735736d752cf71ca39cffd6e218a58fb2df64d3bfc67fa26ffaa756ca5ebdf77748fcc27d9bb1dee917d6f56766e16b0bfd68856ff6f673bfeaaaffc1bfed173da3dbf5667b9679ef7be57ffb4f2dffea7def79e69de66afdbc5bce8b7fd83ff5557fdce6f6ff6a116bfd0d68766e6af6be8977b8dd9be433f12eeefbd7a536ae55ff645fe63fdcb26fb4df1a518476bff39c538ef34aeb6ceacedd8a5f6fbc5f2b67179eaefdf34abbe171f162e015df4d37ddfd47db1c4c49fecf299191f4116fb7fafacda77f2fe6bdb5bebd9e0c23f2e97afebee1f6f5a797ae723c75f9cf3b41eb7f70fcbd64f5dce9a27bd68fee4cfcf9fc83a365eb985e565c74fa7da37aefbf37c2fbec9f903e879e357f5f15e305cdfe8c5ac9a6eaa6b737efcd7002db38f4eff63f2ff41f16a6a5bd1fe63e7b7f3f409e2ff6f104f7752c9b38bdbf9fc35fefb96bdf4ed7ca2356eddcf7acece52f7a7e6b9727f9dc0f7a63c79db5abf8dfebae925f535feffefff21dfb012b7fdf5e5da75edbd6f5cfab3f6f2af590ff339eae3d5e6fae3c6bdabe3ceacfb7bfef73fdfadf7b6d588f6f24fd7f277fbfbedcfd2e826b6eff1b8fb8f53bbb7476e8b786ff3cd8132dffced1fefa7b97abdf6b7 : Nat)

theorem tree_9_01_zero : tree_9_01.getBit 0 = true := by decide +kernel
theorem tree_9_01_cov : allCoverOdd tree_9_01 9 6011 3002 0 = true := by decide +kernel

def tree_9_02 : Residues := (0x19a613f8f75f2abcfe399ab69f8ab4bf7468253a98a6271fbfa2d3fffb8f5fc6d2fcef37396e7a1d5d7e7bf2beffdb66597dd43ef9d96f56fad7c61b23ef37ebbdd37aadcc5f5b1eaade8f46367ad5f57fbff64826f2a19dd3dab7a0cd79ab3ffffe4f50d4c555caea1fdcf73d2cdebfdfb7d9ccbe76b6afcf213b3a7d7643ddc7deb4bd2dea1fb7bf6eaf37f4f8f74eaddfdf1f114e4ebf129405f71fa2549adefe837bdf78dfdefffc6fd77d4f678cd56d9ae5e8fff96146dddbecffd4ecdfea89ddfff7d5f7c0ffdf7ee3d5cfbbf50affecb7e8bff32b3ecfe8b4748e4fbd97e5bfc7f7f6f4867bc3677ce6f2cbb4edf79d407beb33c3dddbd6bc69c40df767ef3f7ff9fdd7ecdf21bce39ab553232e7eb7e5bf57135fbf57f97ffe5ff9f8e35fbf99eabd79f8e6da4c5fddfd73d3fb55af7bfdb57afd71fc1dabe6eafec9d136fe36750e55f925cdbd9affee477ff31e7b9523ba61e2df38b917efd4dffd7a83ca362b634ec2946244ca5bbff1ced7e6cb39abcfd5f59f3ffcd9fffe6cfff3e6beafcf56734d9fadce3ff7694c8918a50dcb1b51b14f057affecafdfa27473ed1e197712a779e33ffb89dffd66f6ce927ea9c2b9b1fdb22e4dfd5d9f56e0fe3afd7ab6ff7bd6ab7f2f3afeefe8c96d9c7e7af55e67f7eb1c7e7fe9fffa7fabf7eb23abf69fb5f9d3132ab5671cf613ecdfaefe7ffbf3df9bbec08e58f5af6eef0f335f780ae7bedcb74d3d9cfb9b0f7984bdbfbf8ff69fa6f7c9c4b8b45fcdf3533ff45fb4dffd42bf77ceaf1dfbeffc0fbeafbffeee455fecdcaffcdf6eed8a1a7ffc5e9d66daacc79bcafbafd8fffdefec7bef7b05fded64a917e3be80a523f5c9ca23e3efeed5cbbc7cbfb3d5dbf7b7e15ed2f4b5ef8eef09baf9737213cfd5b5b9f4ce6fb7eff5ecd2f3bcefe15d4eaa8cac2bc9fffff3567acc17b56f2ee6153d9049bff7fabead79b18bc5ed55e36be8ced57b2ef75fb3df13618fad7dabda6e7df0aefa699b6ffdf53f79faeae179da73b3dcfd2d8febc77fff2d17f7e3919465729058bbf4b547e5b56671fcf553ebbc7f21967 : Nat)

theorem tree_9_02_zero : tree_9_02.getBit 0 = true := by decide +kernel
theorem tree_9_02_cov : allCoverOdd tree_9_02 9 6089 3041 0 = true := by decide +kernel

def tree_9_03 : Residues := (0x55f7e0169d7dfdf16cf00509eb79b0bfbd3a54df93c72f41bf78bc9f857bdc764ded6dd0af227a6fb3fffdc5fded8aa5dbfeffbabd10ffef231b5377dfbbb7ff51b7f9ebd6e3eefcb94d7afb78d5e4a7dee5e3b79afdf3a5bba6de0bef5071467bec258e9e3e8ba1de0add7dffe3a8fffecb9382e7ddf9ff5db71c703f7d96eb9643dffb4afebdbffe56777e3b761fef7f7fdff4ff1afd6a8f9ef5e517cf5e81776d9aeacc70b739ece3a7dd66ff3859d977c6c3f94ab5e2bd88aaf7fffcb7ff9d577f0ff13ff7c27ae9cb769bed33f3ff799ffadfd3e47d2243c8f957daffd0babf0bffe6dd732166e2d9de673f1f69ff6d47cbccbf1b3beae5f8f4967ab7d66fbd696fe61c6ec776fdae6ac3973bf8dc96ab69bd057e9b66fefeb899cf766c0ffdf7ceef2f6391fccfd7f732978854abde69a7f6de562fb3feb57dfd6f92dfe29bb3d3eecb9fbffb5f24eed714e097bb7766d59f4f4bfede99b7533dbffcb677f7f763fbbfbbebda3b2eb9a6cb918ca734d7f77f6b93a9fb1e536ca78df95c9d6feefeb2ce53189d3659d74dc5bd7ddfddfc6efefee6d3ffdbccaed997b7fd2f2f9ab66eedde90728eb7724fadffdf9d377cbcdd947fb49f6bfbead7fcdf46a7b6fe5967bd52a11e94cefebf33f89c6f4f773efbff0366ef3991d7f7f66d97ea0bd96d5693b1fdce9c35675bf6ee3763867f696bdf66bed5e692f1fa757dcd8fd33d3e2b6ff96f8fce67b9b476684cebb67ffd0fd5d0bff5bea9f13c244be27cbfb5ff99effcfccb7d96ed3975e43effc8ff0feeab9ffed3fffef5511bd47ad529fc363ee9b9a1cff66bbe5c7379ced0e335759b6ee817af3e8a7af79f156bf58ff2ffbfefef7f86edc7eee6a7ffdbd7f52dffbc269d769befc0e38edbaff9fbbe741c9d37fff15c7ffbebb507b85d17c7971a437de628e0af7d07b65dda5cfbf59edc7a77be527ab1edf5eb29d3f77c76bd79fed8affedddfbeecad8c4f7ff08bd5dff7fdba551b7bfa3bfffcdf65e44f50bb6b7b26e3bdea1f93d1efd82f4e3c9fb2a5cbdfd0d9ed790a00f368fbfbeb96807efab : Nat)

theorem tree_9_03_zero : tree_9_03.getBit 0 = true := by decide +kernel
theorem tree_9_03_cov : allCoverOdd tree_9_03 9 6067 3030 0 = true := by decide +kernel

def tree_9_04 : Residues := (0x175a133f9fd1c7a98bcd05f4efd615df7ad7f7bfbe3bde6dcc73cefec47fb69cdf4efb7cf968ddf2bf20ff749cfff8fee1d3f3e67f8b7817dc39fb7e6b75cb7c9dfef974956813fe65748bc46fb1775d83b85ffb26755ffcef5fcdb7f3a3edffff0e3b7dd8d16187277deaa3da8e7b6abfe8df7ae9ff8df3ffba3aa7ef67371d25fcf75b99df9131fef2df5be9d49b7753174d7733bc93de9dd5ecad9aff8fd39b7e80f8bfdfacd709a4bbb7d77cebfe1a61e22e5958e9de1d8c7ef6deb7f677dfd93fbded7cc59777b7ef76d8375b65edd47d97bdcedd8e236f0cbf9ebceeee5e3ab721b36ca23d1c8bd97c73fc9dbbddb1d784ee382635ff9bbff4ac93add4f75f4dd7356fc9dfd07f3fd6cbf4e8bffb9bcdfb92ca4cf16afdffaee67f7cdb8b5cae3ee3cdcfb91faefddf01e07478a9e7b6e9fda7f13faa722bffc3e7fcfed4f7fe6b6fde3174c9f85f5ee7ceffdb5dbdb6d3c782da68e6ac7ef2f7efd6ff6f2e96e91597fc97db2ffdbdc86e748b8f8bb9dd3bd9ba1b51ed8cdbdb31b78ad85d9bdcbb9dd1f1d12e7613bdbff4dbe93fe9a8976974f6ff6bf7ef4f7e3567165b41e3cb6dbdbadbff73e77afa1f932e8c7bf6d67fef2b7f3fe7c3ffd44e55fc8fe5bf976de7951e2e0780fbbf75f89df3b3c77c753ad1db3efe6775ffbf568f325349dfb3d9dffd172fd36bfcfe0bfb93f6acebb2faef2bb5c9352ffdd9ffac641c7721eb8dbbddb93fce3e9bd138bc4536cd84ed5c7a77773d79fd30f6c471bb73bde9be2bb7a6daec1b6ef7edeee9a33eb7bdfc9bfbee6fed7b6f7e31b87b971a9a744786587fd73eebeddd2590eb35fbfd1f017ed9cbf1ff59b537abb97bc93dcceeb2e8caeed92b97dafb4f7f8c89fb99daef3fa4b8ece6f7e55c5dffcfb1ff975efb17fd56de715bc557bee4e1868b1bbedc70ffffb7c5cfedb3faf73ffaae64dffa1dc1baee8df623d12ea67fc816a92e9f7fb93ed3aed67edf9c3be81ed1fe67cfcb877f1fff392eff04fd4fbb169f3edf72fb396dfe237f73ce33b67bdc7dfdefeb5efba86bf72fa0b3d195e38bf9fcc85ae9 : Nat)

theorem tree_9_04_zero : tree_9_04.getBit 0 = true := by decide +kernel
theorem tree_9_04_cov : allCoverOdd tree_9_04 9 6079 3036 0 = true := by decide +kernel

def tree_9_05 : Residues := (0x7d5fa86e6eb3bedfa3b7d0b4a65fbff779f6497aebd2af7fb0b5b76672ffb1f1f64d34fb3bbbfd35365fefbad7daf289fce8efb96ff3955477d23fff44ef7ff07d655e6fbf72ffec8293f3dfe2f3a6fefbeb74438aaeb49e1ab27862876ff55f7e15e5e7658479dea28d77c7696dc54b9edba3bfecfbcc57f7a6d6ee594fb5ac6bf1b5c3fd21bcfecfcff5a1bf23b48b579f501f534ea9c73ec2dfadbbdf8dcf042ee572b92f7a6552f77c3efce7e4f589dff336bb848f3b77ffb67b127ffffcf6dbe3b147b3f7f9d7e5c3ff8eb6f88af3dd74539b8c535a3ef97ff9f9f70d76bfbf05df8fa7e73ef7d7b691763afb56f708f6ff2cfb79fc18f669a5ebddddae8dbfb5bffeedeb4bed7ed1d1ec5eefe368b4de5774daf475e5f2c37b2925f5fa42d557bed7dfabf71fee7dbbc3aa5a74afdfd4fae6b5672dcf2aeba97bfad4ed83baddbfeacfdffbafd8f5fa27b93c9f2db24437b4e7acdbdbef74cfdfa17d1fd5ae6c7e7de8d6f935abfddf7bf05ed2be3353f1376c9e9af7b6def597936ec8fcacc7d4b7a0fdefbbfd5ac9f6b17be7e3675abf8be85fbf32ef7dbdb35e72dec224db4f93c9de45faf1bf5dffbf357fdbb5dc1b72b5fde95d754f3b4e6ad675f2bfbf52e5a55c3ddbe77f8efd5fbeb7deaab425fafa494dec34fa7ae2f5b2eea7b2d16c7f77a378b8b7eb7d2d7b77ffdadfdb175bbbbd7a5966f183f9edf34ff6f10ef6adf5c6e896debef7ce7e5f1fba0fdfd6eb0ef9f9ffe9f7c5aca31d9ca2ebbcf511f6d71ffc3a7eb9fefcde28dc7db6f3ffffe48de6dffeedcf121dd6ccffb91af27e73f7c3eef4aa65ef49d4ea77420f3b1fbddb5fb437ce39572caf80af9ead12dc4fd85aff3f37f3d84bfc3ad8fd635adf29a776b65efea33df37fdc5db79d2a3b696e3eeb1457b9e21a6e7a7a87efaaff6e1461e4d58792d7551c22ed7df7f65cf47fbcfc94137ff4efdf67aa6be0ffef722fffc4bee2aa9cff69df7173f914f5beb5df7fa6cacbfdddcdf2cb26f8f8dff4e66edad0dfef54bd75e926f9eeffdfa652d0bedc5fb7dcd767615fabf : Nat)

theorem tree_9_05_zero : tree_9_05.getBit 0 = true := by decide +kernel
theorem tree_9_05_cov : allCoverOdd tree_9_05 9 6043 3018 0 = true := by decide +kernel

def tree_9_06 : Residues := (0x47ef6e9df79f9ec92c9d5b2eff167bcaffe9d3de1598878f9acf50f939ffff1ff7a9bd6b5dd4a6f4ae4c75ee7bdbfafd964b539ebbb46ff6f75fb2b73e7e1579c21ddfecf767fd72aff75cf66d0499dddbf63baacef9e72e971de85d7fd1175c3eafa4322e77bb6affffebbe5fcb95fcfd9eb7b5bec96d1e7f5e64366c1c2f7f3bd8f53bf1afe56fffff16c701e6f8537db2941b31f16fc6bf9fea8b265bc7b7ee1479fe2fbfa5b9f9e55f4be5b72eeb691b049becfbad2bce7d87dc6ac8a79c3f642efdef6ffbb36f6d29e766d55cdfeffa7a7a96fbfcf6fdaceb8c6b9255f237addc3e0b1b1e3f04fb86faf864e2bb879bfbe44b217f76de31debebb3bcdebf9e6bfa6d9fb47ef869dc4f5e55b992fef55eca3c7bc3bffb251eafed8f38bf97f28fd7cd84f8e1f3ebdbe7796d7b7c371fbda6f471f67ef2b3fa7e3e7facdbc9b5d9fdb9ff972e1bd4377a53e242bd739ebd756aafeeb6ee45ff7fed7322f1f7d7576056b7713c57efb3e3969ef0ffbeafba08e73f7db5c7fbeff59cf39aff7dfe3adbefce7105df57dff0f7969c7cdf7ea3c8eed6a06eaebef8f44ceb7feffa2776d77f556aebd79cebd4247ca5eec2bd874e9ff9dbf9bad93db35fe7c7e5fcd4f7e6f8e2f65bdf8ec3edeb69ee7dbd7cf871f21b3ebf14fe9fd1cf1b7f578a4dffdc3de3c537aaf7f499daa7af23b961f7e2df9b65fd679fd7b3dcdd7d7b8c7b6efe84d227dfd9e1dd47261f5f61df20fc78d8d07c3bb5ec4faa49d631d735bf6f3fdf695e5e5ff7fb3aab66e794b6f6cddff6f7bf7426fc39e513563be1be73d4b5df37d920d896d774eda7d2faa79f9da5fdf47f9e2877ede3da64d157f9fd63f68f8cd8294dbeca1f6780e368fffff6a7f58fdcaf1bdcfef438366c267afe78b6937daded79bf3fa9d3fa7dd7ffff56ddee744c25f57c3ae88bfeba17b8e974e79f7355dc6fdbbb9920b66f3aeff54ebfe6ef37fbb8439ea87e7ced4dfaef6ff62ddd79cad269bf5fdbde77ae32752f652bbad6bd95eff8ffff9c9f0af359f1e119a87bcb97ff53de68ff74dab9349379f9efb976f7e3 : Nat)

theorem tree_9_06_zero : tree_9_06.getBit 0 = true := by decide +kernel
theorem tree_9_06_cov : allCoverOdd tree_9_06 9 6091 3042 0 = true := by decide +kernel

def tree_9_07 : Residues := (0xef11fef1f474cbff34e29e2cf99c5f8bf98bb53abd16eedcaf6d793c7cf07afe3fe9cdddbde9ff0cfb60470ff574fa86d2aafa33d59bd269f2f373fd7aefb553358dacafbbd5fdefac9a1e6e7a1d6c18f8ff7b34aeff731e6eb5eee6bedff1ff55bd2c7ef132c972d99f3def9e1393d3df59f7eb3ffe3c834f6ffe48f683e1a6065ee396527eb76aaf430df5e585552c25fd5fd659c3ab655bdeebb3bcfbdafdb3f43d77efa3d0dff7e753dd5dafcf6a5b7d9df58fc54a1fa0f872c5ff9fbf6defda7a71e7bef4f57efaff6a9be9fffd578f6fbe154df1efc2aef6ed7b89a375acee17d5ebbcfddeef795b77b29cadfb9d9afbff990ad7efccc7a9af0b3bbd3fc2f55aae7ff8722ee74f57c573feefc38729ffbeae9ff99c1fa88f7ff266df477fbf69b20b7ef647d5563f1e8657bb447d6ebfa51ff2a1efec1f73fcf7a7d39ffe6d7f3b6bdde1d7fa97de9ff93f03773a9ffb6e84b36fca83ccafb55de949bfbb3ec7e4536ff6ba61fa2a788ef857a7f6fcc8ff3b9eff5715ff3fea3abfde773fc4cfdbf97a87dc479517e1975bfdb289f8df377f64a5eeab7d4cf054fdb3485db7fe573bb03f27fe5efa57fae1eef5b73fad9ffe72f97bcff3be0dfde153fe297f5daf88b77a985e3f1aaaf89bdfb41365bf7fb8bed993ffbc457e0e67fe5d5f7fe53870fddff3a8fabcb9dd1387ff9d56abd0ff2f77343d6578ccfdfad4267ff7d66e77ed4e537bb6a7bddeefcf75eafa1dcd6bb16477addbdd50fde3ecaa1f7dbc7aafffe5f655bfd7dfabcbdf79e39796fdedbf7e7fe8d387c17e14a8fc6bee6fb695bcfd6eaef2b9fbfec2f17dfbaf0bf36fd6f7cf7375def6a9b570e69afeafe90d2aa869ebec30bd55bb5f929a71de981961f05bc49ffdbcb04f1fff35fbe6bef2f2721e7def3e66d3a4d323df8d2f6abfe3fedf59ddeb5d9e33bfdd4b37bfc7c60dae179d9e164d7defeaf77d4d6c6b32ab7dd7aff3b3d3e592f66af317d552d857cbabfc3881b7cc3fe5ef6eece5ff1fd783cf8f27adbd4eddda2f572b7467f47e8e67cd1e51cb3ff4cb8be3dfe23dd : Nat)

theorem tree_9_07_zero : tree_9_07.getBit 0 = true := by decide +kernel
theorem tree_9_07_cov : allCoverOdd tree_9_07 9 6053 3023 0 = true := by decide +kernel

def tree_9_08 : Residues := (0x3e76dffc5461deeb7eff13761275ef9fcecffd766ab1bf9f91e43f8cd33dfffff4bf497771c5b972ed50f202745f37de8bd37f90fafd5fe48e026eae5edfc9a98fdabc57a7dffb7ade72fff7fc5fdd5cda2eac435e67f6defdf6b6e7ce9fb65d2fed1beefdef49985833cdafbffdefb65ffc7c9deb55f7ff222ffddffa1c097f9efbdc7ff6be4afffcb2fc7ff7edbd1b07ffd758de4778aea1f92f975b95d351accaf6e42b771879d3edffd737eea2ff8534b76fefbcdeb2b67efabd6bc7a769dfc3f9d8faf719fc954cfbdf3c381ddb5edccbfa71bfdb2e3197dedef5074b8b6b39b320773ff70d39cf728bfef5f2f0fcfc9a5bfd8198a4171ef5de6f99cfd775ef274cdf2fbe9dc7095b1747ffa9752bc5a4c567e13eae4c2b3cdd1f68576adf2afb46cff6e9d67f7b7c1fb38eff23dbe65ff904fdd4e962dce4d4a07cbddf1223efa5dbdbbc4796d6ee5f9d92a1eee39deb96c05fde1f36f504fbbbf422fd8356fc6eb2138affe1796f4d0e63df2eeff7f5f7bd6ee7f434c5a32c2fe776bdefafeff774fbc670b2f69e87ff51c84d763f6ac1bf442fdddf20af6cf87bfa0369d7b9c7778549b9fa776b69e23ddbdba5f7c448fbbd3e052b273b46972bbf209ffa67dbc4ff71cdf83edefe6b976ff362df54fb56ea16f8bb3cd432757c87e6a325a3d4ae95ffe2e8da90e3b97df4fb32e4f7aeebf399f67baf78e8251981bfda593f3f0f4faf7fd14ef39cb0effcee04cd9cd6d1d2e0af7b7be98c74dbfd8e5fd33b7adbb81c3cfbdf32a93f98ef5f1b9fc3fb96e5e3d6bd5f7e6d4d7b3df7f6ed2ca1ff4577ecebffb7cb9e18eed4276f53358acba9dae9f49f85751ee27b1aebffe0d8bdb7effe3f4d3fff527d6ffe3bdf79fe90385ffbbff444ffefaad7b93e3ffa6df7bffdf5b3cc1a1992f7bf77d8b7f4ba6df973e76d6fbf7b6fe67ac235745b3abbfa3fefff4e7b5edffbe5ea3d5bf19593fb7a7576407127fabf5f09fecbd17becfa2e404f0ab74e9da38eee92fd2fffffbccb31fc2789f9fd8d566ebff373f9f7ae486ec8ff7ed77b862a3ffb6e7d : Nat)

theorem tree_9_08_zero : tree_9_08.getBit 0 = true := by decide +kernel
theorem tree_9_08_cov : allCoverOdd tree_9_08 9 6047 3020 0 = true := by decide +kernel

def tree_9_09 : Residues := (0x1e35ecb8b6effadfd19a0cee33296669eb7cbfbafd3e6fe9cf6b8ff5a6b09488bc76bb2fe37dbdd38e967afac2dd4a3dbb86fc5de7fd1fc6f9c27b99ff7797a2f6f778bff50b73acb745ebafbffa7b7fdeb7d8a93fdfd7ef4de9597fcf867b3dbdcd764b9be47f3fa7f9cedfeefaab8d935964bee1f753aef867d4ba777eedbfd6b56f22edf9bfef6ffad3a32affbcd1afd8cc75bf87bd4defec6a77e7ebb4fa54ade85d3b6f2d40fef9a9bfc5fd9bdfa3eaf1fd29c9f9aeff9f7ebb3b9be6fee516a33fdb6cfb3717bbeff79aa726c8ddf177affb7671ed0fff33d4cfa89ee7cd1ce7c1aedd975fdc6d372f55f54cde3f975b3bbfdedd3d3df9afb46f77d1cae7bfff4afdcebf9dab1bc6967fe564ffeb11579ef6b6b2fe3b198dd53ffb5b39ff8bf9ff8e6eff91b4e5bfedceed5777cfbe83b4e6e777662bf7dfbfbb64d7ab5e4aa9ef9a465f7ed45529b7ecae1d97d63ffedf2e7bcf6ebb9f6c3e30c77fb5b4b10fbbb9bff7aeeb28af3ed59db74b625d3c9f3f65bb5b7c674fefdfcb98fb6b769bf3e4f2e91b4bb6e6adf3d4535dd7bff67777c234b6b7fb8c31f0dbe775dbcf79d3edfff1afa6e1d4dfb652a8adfbe98967de5549eb57ac9b77f7efbf519bbb9d9cb705f7cfbbaaddcedff69cb627fdd9c7fe7f47fe736b7ff2aec66371fd35b5bde7aa235ffc9a9ff9a58f6356e7f5cefd4bfff79d4e2fbbd8b7d67ef2f2edeff7736ba7f1eccabeabd3b2d8efeba6edd60f9ce2cf9de457ccaf33ffc2de39bb7fd7ba3eec4d939567bfdf77a3b37cdb6ff315a29dfd9f677375fbe7fdd67e4e52fe3d5f17ef66fe8ff6567dfc0ad3db72e85ed4a97cb75f9fb958dfdecaf787f6b8cc6fd62cf7fd53172d7fdbdff67edd13dab5aff6ddfbb974af987dd72bbe1df49a6b26c7557ddfedce7f97f3f89f6749bacef6f37987cffa6a5ecbdfafeff2546fb5effb797ff7d75e8bb4d73b42bff47bbdbd17a7bbfe67790e7d8fe2ff9ee8fd8776f14aed0d7d79a5c72ef6fb1fd375b8f444a43596bfc75bce5fd9f2fd77f4fb5e599a5331dcc1662fed7fddb474deb1f : Nat)

theorem tree_9_09_zero : tree_9_09.getBit 0 = true := by decide +kernel
theorem tree_9_09_cov : allCoverOdd tree_9_09 9 6073 3033 0 = true := by decide +kernel

def tree_9_10 : Residues := (0x3d4f6977f77e3a7387f2d6dec0b1bdeb797e7f9b6517f7b1b18f6fcdd8fb4bf7d3e75bd3d76d8fed1ff9fed244ae5bffa2b6ab79e5da99aae7f6affe277587a1589fbe383d6dcafd6d9d32cb325b1b2bbead003fb14fa6bbf61bc4f697f3f695fa9fde1ed4d1f8feefbbf9fff3e6e06dfafff7ef787dbdfe3dd9e997f5d9bd99ea8fd3f7ff43b4dfff396c633a303fe37fefff3835760f9b67ec72dd16cdd6d9c1777df3fe176fbe035fefd56ed7394d29b3be7ecfbafc5feebbd7d8dd5cedf49f51fdb6de5a2af6b4cf5c63bfa3d9d9e48cd8efe37f3f9af2b32f598fe3efd64cf1dbffbe3dddc5af9d51be35f4eb59beddf59f383b85a57b7fd0d6ee4057f63150a75dd58a3cbe65fecba91fd5de7bfde662375dadeef7bfbbdbfe1116efdbf71de15f77949538faed95b67f5ee2f72df761af569bf7be7ad76f2f4d7c21212ec4d7de34385c23a6dbb3e4df8cefbaf1a1237db81f4d9df4fc7f436c77d4da4f85fab43595efb4bfe8b6c771f98fe0bff7b1bb8f77efe7f7eef1dd8deffd07f19f8ee36d17fd2df7a9ac2d5fa1f25b2bee36c2fe3f2fb9b2f81dbec4858f5df731fb27cddb65c43a1c2c7beb237484843eb2f4f6eb5e7defd96af586efb4ef477afe6da9b75f1ca929eefa87b8efdbf768887fdbddfdef77b5baec4667bfde7babf895d37fa67d3c51abbae50a8c6fea02776b0bfedea5a1dc1cf9afbb7d9ad72fac7d8ab9f5a3bbbc7dffdb8f326bf7c7f19af4cd4f59fcfec7f71b31279b9bc5fdc63af32d6f545a7b6dbf8af92fb73abb1bebdd77fa3f5df37e7dcd94b29ceb76abf7fac07df6e87fcfbeee839b6bb368bb4e37e6d9f06eac1cfff7fec7fc0c5cc6369cfffb2dc2ffefcbf15799bd9bafe9979bbc7fbdbe1ef7efff5fb60767cfff9fddf77f1f8b2b787bf95fa96fcfe96f23d86fdd65f28dfc00b57dd4d8da4cd34cb9b6bf53b6bc1c7df91a85e1aee47ff56fe755995ba79ed56d45ffda75224b7f9ff8b7f1b6ebcbdae7cbefd2df1bb3f6f18d8defe8a6d9fe7e9ed7bd8d037b6b4fe1ce5c7eefee96f2bd : Nat)

theorem tree_9_10_zero : tree_9_10.getBit 0 = true := by decide +kernel
theorem tree_9_10_cov : allCoverOdd tree_9_10 9 6007 3000 0 = true := by decide +kernel

def tree_9_11 : Residues := (0x15bef7fb5bedee929fcafebf512f76fffda59eb08eefffdbb7357dbd5fbd9af7ab43f26d6f77677cb4ff3ddaf7eb3377dbd6e4fe5fabdea9ddcef4cfc7fb795c6fa19be738f38ee9ffa1365ec9fdc5b6eee75779c2c1ece2a6a7b883ef8a3c05b0a17b7cb7bc5eb2bfca0bcebf677cef987682f7dd2d7dc7bfa76fbe3fbfbe9adefdb6dfb7c38a28ecff536ed51690866b78b89fffafd7abcf7efefd256edf7e09fe9f253eae775fe1d0fc9ed7ff3beb43c9f54bf3d4ef7be5796cbaf9f825cffffee0bdbaadff74659f9a96ae5f7ec8f3af3feeff3591b30dfeedd8db5fa9e6777b8f79bde6f8bf35f019defdfba945e619bb3e5f9d9f6dfd2cbe633d76dcaeb465b6e4adddeccef8a7dee4a55f9cbae6aefe57d44e2f1d5f555e6cdebf7deef3f835cff17f37befe7b287f33a5d146fd057e8c6157db7fffea39e1ffab7cbabaa665b7fff79a373fd0f96dfae6afb736f70a76df9eefa3ebedf65f2e762b34d69824e6bd1af2beffb45fec4b976dfbfc5cef84fc67bfe6db7fb6d9ff798fc87dce8ff7edba748dfe8b7fdf53d62f59c9065acb351b9d3e9bedf5f17dde7edb943bdb3b7d59d7eda7c2ff3b167bfffb699957574fb57fe1e715ffffb6faa18c5fa82fd8a2e9733f85379fdf7b3fa3fceb07f3ddefbf5ecd9eaabeae3d1c8afa9fdd59d74e7ea949def947dccdeeed49db698b5d4edbaf319f4d2fedbe6e7e9f376619e8a577efdee603eb3f47d9ef67bc77bb99e57eb6c6eddfec33626b3fddff3d73c4dfbe9d5a567e698bbfed576f41dffffce907e7d74da7a9f7bdcaf3f4abe4f0b5f73ffade4fc2e1febb9d5f293e5fe41fbedda92fdfdfbcf57afd7ffe4747b598425a2addb2bfcdc51470fb7edb6fded65f7f7f1f7db97f78efad2efbd05b867dcfb9bf5cf414ff535e8f7b4fb7a143680f147df047795951cde0d0e7bab9dddb68efe4de9b217fe5dc73c739f6617d8ea7b7f8fccbdceee55ef57e9fc9daf6fbb335fbd6ef3fcb4fb9bbbdad93f0b57bd66f7eaf6fab3b76fffddc435e696fffdbbd22bf5fd4fe525dedf6b7fbdf6b : Nat)

theorem tree_9_11_zero : tree_9_11.getBit 0 = true := by decide +kernel
theorem tree_9_11_cov : allCoverOdd tree_9_11 9 6037 3015 0 = true := by decide +kernel

def tree_9_12 : Residues := (0x7bddf3fd4717875636beb9bfeb4b1c387ecfef6a7bcfd845e1eb114f4a61423d26612e927bb6c7f69b5ff50fb16f67e4e39f64bd0f758fc7d64ff75fe3f2f72bffd6a95ebeb7101d6ad2a4cbbfe5efc3fd89df788bc9572d1bfd8c6fbafe9bf9939e9d2f67ebfffd36dfdff09a27fd2afbbef5f6d26571ebece5fdbf3ab474db9f7a92f7f75a67c6d7ea7cd57bc2db2f9758df94067fbfe6666e6f1f7ed6ed329a57bac8c1bc3c6ac8457dcf714f9e069bffde76deba3bd77e77e90b97ad7e2eb5aa897abd7b7fff89bc4caffc6e4ab2ba4f24d97939becfbfc7b677b99f939f3ffcace3bfeff5dd443fee7a17ede5fa62f6c53af374e7ad3f647fa78b92f6373efed6d5c3ccf7f5f97295ff67bd41d7e7fe8e767595bf29f69e113adf8dc3e679b07fcff537beac379cf9ffebf4fcf84bedf837ff62da4fcf0f1403298fcb7fed71bae57fa56f691cbfbfd4061fea2edfd5247f77efabc07c7d66bd69bbee60ffb266e3ff1d46ea6953d5a75dc5c96f3a4c5679afe54b5dae2d3d7fa7ffef6d7f5eff3fe1ff3fdebfadbdfff97faf2d1d6eb4a9fd679a8c973da4e8eeb96af2a595d8ae3ff1d9937fc19df765af59af8f80f57dfbbf892afedd15fe180aff7f4e25bda97fa9d763adffb4fc65300a3c3cfc96d1bffb07edf487cfcbf5ffe7ce7b0d5f7b2bfcff836799f0ec7ed7221e5be53f6a6b9b9c5ff9fae0af79bfea53a7ebfbccf0eadadfdf3b1bd274797f89bf2d79cbb3d728dbd197e9edfa179dff08aeebfdff71cd4fff3e727e677b9b78ff7cdf6727a6c93c9753549d8ffd4c8f647fffb7af57a4556b5d1fad7a7425fb9fbaf7175edb9efff6581e7ca3bcefa884d58f0f60c4d77a96532ddadfbe3d9d9999ff7f980a7ec6ba7d36d0f7aacf95fad8f996bbfbd257be76cb8b573f6fe9cdf5e3a992dbebdf77d52ff91643fefedb2ffff5f9bd2e5e7267f65fd77d8c6ff62d3aa4f447bee46ff0fde9ff74c952d5ae023b5f5ea55afff53bd3f1febbfc9af8fc6bbc2f49be71c9f9bda37c2bfeb65bf8db77925d21992f10a194bca235e1e886fcf795bdfcdf870e34b5ff675f5b1ab87a38aff3eef79 : Nat)

theorem tree_9_12_zero : tree_9_12.getBit 0 = true := by decide +kernel
theorem tree_9_12_cov : allCoverOdd tree_9_12 9 6221 3107 0 = true := by decide +kernel

def tree_9_13 : Residues := (0x3ffaf59e4cbf6efff476db8b636add5cfb936ab6ff9f7af527e9fdc73e2b2cef4b89fbd9b85e676f7beb25f7ddb76cf6bd3ab1a55d5be3408f7e7d3ffdbfd71c6efb99977bf69a739531eb7f870b83b7858f2f5520492d0afff37a9cf235ed94d579fff7fadfb7fb73f4cabe595bbdbfd9f69b17762f7a7ffbefeca9eaabe20fdfebd22778ec6f8cb2077fb77df691bff9d1befcfff7df7588e8ff79d66e5157bc0e7f4bddfb8675b1344750955ffb4c5bb6db8fb3ac7f364ffaf68fee577f466d53f0fa7b3db0f524db9410f2b6a5b18919339f697ebbf6c7930f7ddafbb7f4cabc5d39de7aef0723dfaed776bbd8bd8766e2cf15a7dfca77e5a33127afa6c35aa13aeb27ef2ae1d8d5a7d13c77bbb73b91a3fcf135e2a3cfe3ff156bf6f4d1173fbdefed17af7ffbdde9faf697a7dbfcef373bdfb57da3fad2de9bc7f51dbfd391f4ffa92cbdfb4eaceedd3633de87f6d73cdee92e37fa6fdb36e84f89f5e3ef79bf8c2db5d7b17b85f5add5dfbbfc5793ff5f7f5e4827eff9b3f59d5e6fbd66bdf67ab9afcd9ff7e4127afefaffc9ea3fddfbabb5afa1de8debadb431fd9ef7c7af91f2176cdbf65fec74977b3ceb6fe17bcc6cbb773572dfbd3495ff2f89cbfdb8afe3d97b4b5fc5beadfbdcecf73fdbe5e96f5f97bbdffef5e8b7f7bdfce88b2f6fd6a8ffc7f3c547ac8f3fc589dcedddee3c8be5ab1b8754f7e4d75c855ac365f5e48cc5a7ee53fbe5a8f34766e1bd1bdd6eeb75fbc4e0f75e7b9cba3d532feddf5bbef0c9e36fdd7e96f9cc98918da56d4f0829db24af0dbcde5f0fcab662feea77f16f5ff26cfe35cdf1db6dda32dffaa90ae22c8dae61dfbbd2fe703dea8a766b9eff1711aefbefff3f7d8b9ffd896fbeedfee04d31f6371ee44bd7fbf047d5579537f7dffe5ef46ee8d96f9bfdbdda9a7d532fcedfedfb5fefff9eab29b7ac4f395ecfff50b49204aaf4f1a1edc1d0e1fed78ca9ce596fdee999df7638ebfdbffcbe7ef102c7dabaa58d5cbd6f36edbbefa4d7def6e67a1d9bdf91d2f734d47ce3bf97e4af5ef9ff6d56c9df3abb56c6d1db6e2fff76fd3279af5ffd : Nat)

theorem tree_9_13_zero : tree_9_13.getBit 0 = true := by decide +kernel
theorem tree_9_13_cov : allCoverOdd tree_9_13 9 6151 3072 0 = true := by decide +kernel

def tree_9_14 : Residues := (0x94fdffeb74b67febeddfb9a5fdbba3bcdfcb7acf9e48ef15352ea73ddbdf5fa4effbbbded93ae2fa8da655f6c350fb3ba9dcf4bf7fdf43f6cf778d36e2fbf5c6f5affffb63af11eb535f857c72d977ded1cedbf51bdfcfeddff76e3eefffc7cde53151778e145c26e3f1fb9efdaff7fe6ad63deed855fa7ded5fe067c5068d6a8ff3f6bf1ed90d2e4f6f465fbed3ec6b7a3f9ebdd3e93a9aaf9a86a95fadfb69c6d1edf968ffff9c0efb6bf5bfe0bdb5e7b9fe17fd8c8469eaf7caf9c16bbbafae5ff77ddff9fa9d9db653aae3a915bfa75e62a7b48ce0931a7f3fdedfedf4ce27fffdf3577ed2fec7d0795615373eee38f8b07676679efb1e5b1edf4706bf8ad07f4b34e7e745ff3bb6f3f33bcbb52f5f9e966c2f7f2effbddfb37faecf2f81f1e11ad8f5dbd577f8ae3ee269e217f1bbe24f3de68e065bfaabf5e7dd7d919b49a83aee6537e6b2d38f56f37494e5fb34efc9e3dc51d9ed787c2fbeeaf724fe58f3eb3263ccb07e9b7f237b71bdf2e01df565fbe7977f83fb4ffa8ffbec1cbb0f0dd3837dff15ff2dfc1fee9e7dfa6afb8074fbd8edec4fed97e0d33c64cd7cf1a7f24ef577df43e1eb79b8a3bc793f72cdfa7292ecf6af1cb4d67eca6775c1592d989bebbe7afd55fda607167bcf247dd8fe84796477c751feeabdbaf1b58878f81f4f375fecdfbbdff74fef4366979faf4add3dccfcf6ddcffa2e7e72cd2fe0b51fd60e2fb78da78df79e66e6e0d1f1c777ceca86a9e0be37f4b7eeacfbfffe4732fb7fb7bfcfe58c907312de5467ae5fda895c755ca6db9b95f9ffbbeeffa75f5ddd6839f53ef57962131bfe87f9de7adbd07fdafd6df7039ffff169fb78b6396dfb5fa956159f5595c97cbbd79fc5ed637cb7dfa62f6f274b09b78fd6fcff156b160a3e607fab7be5faa1b77bc6b567feff5bf79df8fc7643a2871ee8a8ca7b3e3fff77c76effbb7f3fbd8afdb738b7bee9b4e3ea1facad788f5c6dffff5af63afdf476cb1eef36fc2fbfefd2f3b95dcdf0ac36faa65b15f475c9b7bdddff725fafbdbbce574aca8f71279f35ed3fb3dc5ddbfa59dfbb7d7fe6d2ed7ffbf291 : Nat)

theorem tree_9_14_zero : tree_9_14.getBit 0 = true := by decide +kernel
theorem tree_9_14_cov : allCoverOdd tree_9_14 9 6163 3078 0 = true := by decide +kernel

def tree_9_15 : Residues := (0x1deea90ef5b1846f96f3f3f99d9ccaf79144f62d07fb6ab64f59ff494eff7c3ca6aab679d2fffb8f4fff59df4d7d4b703fac0d10be6898ffeb8ee7073d5e2efafd9fb2398be6bf87bbfbd37bfffa09d4ffa719fa5ffa82f399e4f6727f0f655fdf20f9471a77e3c183efdf559ae6add5450927f8a99e2cd4e12abfb5e4b993c9c8ff3ae9feb45c1df3772a376f96f9c7fa01ac7ba7f7f4d5d24e3996ace1f56f16df22f24ffe267ffcc6f6e55722aee59479795797d0520f7fbbcd3a72fdefddeb7f4d7dbcea6ff93faf3fc2df9ce6e7953548feef4b9d6fe7b75f4ecf9f90e95abfeebe0eb9fbeffefebdd868b87c2fbfb5dfffd259edcee9755ddeffffadd97c9f8dfaff5417726abb65a73ccd969bfdff3dddbdfff8fa5bbeda877ce1dffd8fcacf45b2dd8c35b3b2c63e2803b499ef78ed755d7f0e3adceef9df65b4fdbe6b97ef75e4f55caa2675c51907666d166ceff5b6ddd0b24b6fbfc6b9a3f7bea63156fcf8dcbbf866ddb52ccf1ebffc9ffbfecfd7f193fd9f3a9d1fcfd791afd627afcfe2e573e6ff263fafcdff7fe4fff5e3ccd2b6ed987f74ec7cfdaa3195f7bf16758ff7db49342eedb6bfdcd9a2d99b82628eb99154eabc9ebbdfa759f6fcb69bee7ddced71c3faeabadc7bde64b70051f18d3736b0c6ed368bcd4fc6ffee1cfb856df7697c7ffef6eef3feff65a6ccf3969b75593ba0abfd7ec7e4fa6ed7fffdeeeaba5dcede692fffeeb7f7d0f874586ef5fdffdf7e75c1f5dff56a5c27e7cdcbebb79fdae74bddfc4ab2a79d9ce7ed0ff3d7f27fd95cf6facbfb5eefdefd3972cf77fbc1282fa7aa7a78a69dd513aa9dbd8cfff991ffc93d13eda3dabe1cd5a671c92eacbfbf9778d6017f8e7da7dbb153bb3ee0e8b5fe5d73fc4e4f26749eb7f5521cacd1e6547f92428aaed59d66abefdf060f1fb9638a7c13efea9bc3f939bc9e673d057fe97e6397fcae417fff7b2f7f7787f59f467137e6fd7dd1eaf3839dc75ffc6459f422c0d7f03b4afacbee6bffcbc77ffd2e79b55594f0fbfdca4bfe6bc9b55b7f82d1bc8a27bd4ce6e67f3f3da7d88636bdc255def : Nat)

theorem tree_9_15_zero : tree_9_15.getBit 0 = true := by decide +kernel
theorem tree_9_15_cov : allCoverOdd tree_9_15 9 6121 3057 0 = true := by decide +kernel

def checks_9 : List (ℕ × Residues) :=
  [(6029, tree_9_00), (6011, tree_9_01), (6089, tree_9_02), (6067, tree_9_03), (6079, tree_9_04), (6043, tree_9_05), (6091, tree_9_06), (6053, tree_9_07), (6047, tree_9_08), (6073, tree_9_09), (6007, tree_9_10), (6037, tree_9_11), (6221, tree_9_12), (6151, tree_9_13), (6163, tree_9_14), (6121, tree_9_15)]

theorem pass_9_ok : filterTreePassMulti 3485768371820095390302667641526666929379068359490819605918899 checks_9 5999 2 1 [] = [9, 10] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

def tree_12_00 : Residues := (0x474c00611f1ae285e25c5941769321300bf085038c00814622cd2540fd62c636508c93923400c0331812699b8e72e32e7e0aa22a3c0f97a083586828c002700134ab0e52864c8017389806e121c0e0234a17725f948e93e460b284041411822d8904810008a373d0962070c810c1a2c4bd091ac810341236813080c491f250995ca0981f40a688a665410880a2114988348e424040f438a59308d3ee5af080d9c003c00210233fb863118004c92855929146d0a97180543e1f08b40a020a106e022ae6cc4cd3414e5123008f107a032f4c8d06832e81e0312a0d3eaadec2c68d4e58b5f6798366e795973c3674cb183018008425cd4a80dcf05844057a89324772bb850c4d06c18ffa141c0846060088a8188244009a94ed088601426708eb5c010244050230548859016840816722d2b95d7415104aa91ad88e2ba9088fd2838cc309104e0cb0a228017c498a38f5d8508339a08b4a4c3640a9a290c4aaecb998d1580b044c91d0ea487390e2039045020c1ac28c3a880e6d2442eb8a80f86e68d01394c1c88cc66a405380e42e5570c07689528b13f6a0ec2301ce70f20f745b83a8d028944c04091660440381008167eede3a02820110045952d140b44d302d8e3d0636a80c7220855248a5b581c84407048c46ba20c6188333845371103c841a0b04c2cc60e10ca24d0a148b4c5944a83851a002d2a816124255c100f5200253c3f919c4750c12bbf1a941b5f208450b20d5669f083633c1d84a41e292b2d5d0b087c36a17211be52ae1652140a312525078a322ac1ce843da8640404cb249646ceacc01272e48821e3c8206424899436094419d07429237309ffb6201deca3b354838647a9aa3df969e3301b6dba1183ec38244186ec090c261c7090338602adad81ac7496ccb0d889b6388f38af07f85da8916052a802f65244803253bd854034d14940cdcdaa595053b37318884e21286cd588501a74684e8d2350892c503422b7688988e132acec911569cee8401e78d26162247080e08305d3998b210004c5de07900cf0e148c800b4989 : Nat)

theorem tree_12_00_zero : tree_12_00.getBit 0 = true := by decide +kernel
theorem tree_12_00_cov : allCoverEven tree_12_00 12 6007 2998 0 = true := by decide +kernel

def tree_12_01 : Residues := (0x1261680acc4b800888de0c589f20af2602286e90b7027143088dac29e1151c022a8a204780231d8f044134acc0b482422d4a60a689ebe96c0414440482a0ff02b5619cc0a740145530141446a877915646c875515070868488713035958071f0a0ba272845b46a6558c1db96632a8a21e59e73d4c02a46599e000092028222020005204a4adebbfc793802f4cba2151ca2b47eba1500618a2705c1b0110428038c68012039a3360a138ca11478c01997944f8a0e12e4b23eb6949bc093010110e078014c3da06b6d9d8822d246c25e09b42f4851076c0fc87e9a1a2321aea4b98541658444174251cc0e2b18248d7f3e0190204d1e4b1b051010340015016889b54201afc4190c88125d04c10294832a6a387dd4c2dde3b886cc066610a09465fd0c12953a0702434d5552b0ac042a9209620d2d62e86a042000a62484f10599058970601311c06a6aad1240d0d0f9777c883d8187a29e56e3ec8000280172a804c493d30618a415524b686014098308c0100e00da042794096cb96ed36b1ae1050eacc8b2911a407f12d8e32a604338f4434a21705c41a62f807018e9a0841053970a955b8a2de918624993081155052367e236af28974f144b110228ac2a474e8ae72c1a5030405a19c40443174861018a00b57c0d23576446c56e30bdc80d0ad1d5c5023c48940972f08997654944a043a6379e522124481cc556e469cd54f7457690998990b1cb2b45433a2273b20ce8d7b007f9a0f918962390c528a77edb28930017a244705ac47ab4ec142433daf888ef5ec20a8a029a4c28f8c60251d3bd34f5b53785110618087034e40d7496d176761f068e22b0061a330140a106472c5ae393f2444622d022c034c6420aa1476e44052346a6eac196402e6ac4606a10ed281e11088b40158620124000204607605823c2685908956502130c30e39483f514e6d4db9a01a62b5690ae9c489100d022f9208415dc8d4e052ab384901002051bfa41c98611401211234130e09b78a015016f30481c0243a82404d4d0a112bb1de62dccc44608e680ead2b48e48310e318c421f5 : Nat)

theorem tree_12_01_zero : tree_12_01.getBit 0 = true := by decide +kernel
theorem tree_12_01_cov : allCoverEven tree_12_01 12 6073 3031 0 = true := by decide +kernel

def tree_12_02 : Residues := (0x22604741b52c6280200c0518104193b8c8fc12cb8ce1620ca100900244e5af8a2984043de9ad0020cc208888d8da17e05021b8142126ec4c219a00839c91e1b273c118686634000600662279b95b2455c1a83c7eec562c97316be0240c42a19cca7859757082c0a568208545155f060da57819605183611453868869167240af1cad84bc398da1182e33453c8c670ac8820378c11036e904810b04b7b45ca98a125a2923004d561a81483120446f2ce09c1b2890ee6034a7010b2022a38569ada19c2c12e1382873c0223041024158690a0eccdcfb8755b0a49828122385915320ffa4e079131efd2a282c54ec3a144c00f4cd0447d5561add09e7cce079012fad4c5f4e950c4761460099292c01c7c53d2280a82101260fd4383ad156014611aae09360198132a6480bc039bd1711989610c2cc961211142650da2c4314b84083a51dc85e085337111708dd4b25026061771d6897a94b06b413b62404e0e992e3d323014052c851c5697d06441b35c2bc09f204435203ca5c10d8e303043c123eda075004fb0419c74081c140c261a406d4504b80320982108fa4c53acdc380405608e0f880968d200a3508c98410b8d525e1912827502aee33ec20ebaf64609aa80eba066ccba00c2390502b3920d86372f7100c9e252ba3cf4a6800864742310add531ab3044a0162b4240b20bbb2ea800123016229c28b1547d623a87e9c0eac9146041e4f18a670a08208ed5f189b21023f33f548d6f825074e7d5a0042037877e9467780ea481506a018b84a950b6d11441700a608cd5c4c0ad20e0f6a24717510272868d36db916a1820e4c2e5118315a40730350b3300fbb4842200535c011a1c8864e52a00f7c88c81e6b1850e2782633af57310651d1364162ef14829469403241853210a02ec308310d20eecc4006d819f1c93589642d22b30140c28440ce9d81a805eda19508559481050b54c7a6c0246f0251920450e5ce9d106811f8d48fc221048a4404190465dfc77d760d20cba7f1a5305a9085be20a7a1551094b4be1d4660081608a322007d0500b : Nat)

theorem tree_12_02_zero : tree_12_02.getBit 0 = true := by decide +kernel
theorem tree_12_02_cov : allCoverEven tree_12_02 12 6029 3009 0 = true := by decide +kernel

def tree_12_03 : Residues := (0x3a860020318e1984f8f90136637e14b0603dc823106c7fb1696c1aa8b508c96a8003857843f01e841c920a9500ac6e013964287e096a039433eaf1940180680b6b584660181140f4402d604517c252179a8914a41bdd3a9fa185282f7f23ba0ff508952d102a5c43472ca60480ca7459424288904fa5cba308a53f18c2e7a6e170a04800c1252805a5d43449c3a70b99de5549115e3a21288816384240a833af2c2d204b208206d03490fc5200622599213a44460224000a05583404a9e887d40ccac5c20b2747b35a12aa18d361831609d828a0e201181113ab2301c241204092dd8234a8082430316b21f201e8d8012a4b0146310dcc08dec9385cdcf51c39a44c0b011683938010c2634b3121b94f35904818aaa47ab3ad8932094612824487b80dbf08408d2a30e154d5d920bd5e350d2396248034c82816dd01d08e94472104d487d4fc08b3088481f925102be54b7c411072e489a7a6231d50a200200024257322419ac2a9331802404c2d0f3c509d2139b410d534f3220164980215019fab541e90260539a98001783088f870d49e0220468c30c8bd9802437911adc3452308ab136a481e442055c53b01a40060cb067ee7d8720bc5b20338fa452747986671146d44e132906660309b299c612c0663500350c444a5e741610560159a8184058812622587ab07bdd35c1037037a46c8ccd466d7245e81c809b1786e60cf33a0822e0b1bdb000492c74400d1aa02b2b6c28c50273181b3474da5a411503f2403600fec12aa02022b69440a8840c2a0d42b30ad48e10805b822a6810910e250a46565b29653954843a6a1052420c1deff852ce030b8a85a24cf649172c2ec99d78a41d6855a66c1b0360ed8d802001834e392cc64b25a010802a1918751e6c4e46cf2289aa2609d98a2d84d0858484fb2c6c67ba818c28c2d30afc162d0c93ce02f661380db8cbb74972e47588cf8a04290381254c3ca1c3d264013826101a64706c05a14c7281ea8282c0cfa778746444d809082dc45d01ba002399978ec42423288292054f760ded190f808500e0259cca30b1 : Nat)

theorem tree_12_03_zero : tree_12_03.getBit 0 = true := by decide +kernel
theorem tree_12_03_cov : allCoverEven tree_12_03 12 6067 3028 0 = true := by decide +kernel

def tree_12_04 : Residues := (0x81235018202240662cc4820138190f775a75942be667a4d82cc90555cc1f842805c3c0c8e400c41062dc23b08d48178b0e5748456223f445ad2a10862ec588008442eb2ce155c40942a3174505a1f431e360d3e616a9b2fe044ac2a4f3cb5401a1d4134d28004e44bb84d421200d42aa310025023280e18a81d43a69016718a0887500c740216b26a0428195242a950605213823922789172c09348d0d86aa05b60047e8b98082f534974460085b32d9c1e806ce019b00d405a85b11300b6e2761438141889924230a02dcc12a1284440c48107d30989440610e8010d0e4a723843888d21c03420c9449212f9d56322a709409902352071aa19789aa00a38c2b80940d035c45718c2c01a001d1522db1b980c44038432064800559eb250011a51609abd6e8470319b4232050100a0e440df48568414b200c8ae6d806148645f0681af0fa430208470248f32e94538462265c03869f525a24722fe81a1b22158a16e018a20aa86e9069d45c522c3d9c1940588464254b22486856855c4200ceb4e6630aae60c2718db402e8181c462dc50a0102119ce31c4617cf3201b0241d0a69128bfa22e288104578b853910424ed8bd14c9903f820010100af8f045189a69fc2c0d0965042413c31250e55206916248f100913172284508fe889a8a4022ba608306dcfc5a49b4247c0a60db2874b3932b2b2c1729330109f40f907ddb50608270b60c72253a4d9f6522872f1b4070252ec051926a50c8065519a96023e45b2c446a5743915e0d51be2b146460488143d39860c0354889b52207f0e2a650151385080c822d688883c11ea3030216a293e4b2370a039bcce2a0165d44420f0f48a0dadb858648435a4ca83e074f98e444e346c405d62f13501e5b10112737a18748e3a304440b516e00288881e324b55d5d120594340772caa83200bc0809940ed9d60fae03a3ac2032edb6c62fdfc671a7820810fdc48e5250a68a827c32128f0ad2a60a42fbf056f42fac553c048824e902894021714ee24ec5c235baa4458f92acde0c2d4139314842f2144939a4502081932361048cb : Nat)

theorem tree_12_04_zero : tree_12_04.getBit 0 = true := by decide +kernel
theorem tree_12_04_cov : allCoverEven tree_12_04 12 6089 3039 0 = true := by decide +kernel

def tree_12_05 : Residues := (0xb2966416873a95321a9a4208e0cf7b0c534e0a8e368e0a01e9d50980b242d34d4abb31a02be38506e3d0099067dc013005d7123540397c0e9281341414790f0993e8897ad6509a1880382098eb0cf3063210812904ac8267f57619e4939061c8c4004dbc5e013d6ccc66120c0e6063417a4954a8484c91472630901642921306814a08604b536ee47816083bc92910293134f050c4408694a950e877b6219d002a681d6804c303580e5070062f86aa5ea2103c0090e4082ce26058f2d81c026afc0038d8900464c027822a1d65049a020276644339ec448037ab4401ac40ca105ac9254650bb4110d32b3285812d03b285407085ac224f30822431895a061579c3a15390cc35086c302980c2f052ab6298fc8d750fb06b74552b34435c6049438324d4814303d1207aba2389b024472929498901c3aa78f10d37c444484241d522da42aa82501cd5574440376210a50134825b2d0d9d11381701233eb012e412256ddc514a4cb537145a524aa494c1cf2c488018c5c56e171f84249d920f632c2229f541a09294cf129d5c1c6361f00c26b073ebe0120ce0089e01240167386000402cb8fa64036d0086d5172671922c0a546150c81c21016668c4b56662882720c9cb1d05301e45e1622e33cd61500410eec5f1784d85e03acc3c0078e8fc57e09035491dd560b958a880150b48a64f510060e30e85a0ebf818b40cdf58a318caa105055c608935229321300a0d2272a4b84c60a9168a322e465146228796124b68687b840bc22c4729a0f424b49d238c8f980bf19a9860038b78c5f9348b2124864b088067a86643082ca240e10a1da05011e8054c12401805d6e7429a00629e4a8213632c6778518626aabc6ca1a42180102db5440331913981608c0212d90d24448c72387845101170f30400ae084dcb0223080242a2703e42e0c0628ca2482cb65a9d3a010ba10c230f87866629420ad0a3181565b791801a4d824d5d2f431500836b56c761458d522f4c38c932b12222cc3f22cd2790982469ec12f260631010818d111a68b292520ca133c46a0114760a9 : Nat)

theorem tree_12_05_zero : tree_12_05.getBit 0 = true := by decide +kernel
theorem tree_12_05_cov : allCoverEven tree_12_05 12 6053 3021 0 = true := by decide +kernel

def tree_12_06 : Residues := (0xc81e2043c82d8e994a16092aae2bbdca3008c1c0203c079587004c118aa8aad6415273416642d26c94c93e12a224c1e11d9b0801b841a200299436284c92a001f37123a6182d069b0b6e53162d6d5a04c33be8950003c4ad290fa095589407c7346b5d60855389de602017521cbe80756a75ba0d80ba4808e235a2713832765106129cb39930c6009953ebbc66271423000ea040c3a319b443311e6aecb8ca0277e016158e61c82cf0013d1cfba89843c65829bea6c050154d47aa6199c07ec8e0138a061c4013963e41810a8bc330249a31c140d35054034213f1226b24e0188c821227b3d020f4d4064ea97833089c7532009160b21821826142b3a05804404cd36bc47e1a901981730905c11606115009a501982d66426302c3857db6043801d028386d0ebf0bce0e0c70992096c6d08615290805c982eff42891622018966c9032c7100c54a3e1bba0246453cc0161aff5212acd6462542c08dd11114c8830827084405e539243d7c63810cf6981000801007122ad94144926213bb085c39d95b62c0585cee0e02251240d8d9a74d4004a695080c03f050e0a0a0027030cd854aba721c20b88e500ca039bcc4e21073007909b442316e574a969a5841e9a300922dc0995048c9b3e41426a34ee5ce1a01a0cca50085ede8c04810801a91405333fa23405c0f14b0b2453f044e28a70032102008562848000c517dea5494a50ead98aa42b2ea9826a3b02d284040f5fd05f01990361a957daa8750bdb6a6e0405004a8306c461014f68da693a20b8cdca651742b806a56b2099521b53ca688302402bd28d4915e104a5acad6e03d8005b3270c014c40048347385c8aa0058e01424866aa1004a150e0278154f86a400360ba9139c88001b394000e9cc7e545321740f4d6c252d800c5041733dc046a8241aa383809b039719d99951144aa378fa2574baa590d861210ce400c0d96020ba8d99b09a026063c201aa488602c06edf607064324227d50629e081941022c5929104210282aa69910444980314446a247dc405be6ac3aec46a33047852eb322eb82692a1043b4910444a9694158860304de1cd8149f045 : Nat)

theorem tree_12_06_zero : tree_12_06.getBit 0 = true := by decide +kernel
theorem tree_12_06_cov : allCoverEven tree_12_06 12 6217 3103 0 = true := by decide +kernel

def tree_12_07 : Residues := (0x6cc08ac2331084212180ae8a513160948401994280a5509e96b0f32016c089b6d50130d067848523fed5850f0b76b180dd03751c430c8ab0b6d03484c182c30a8128cd853c87b2a82cb45b844c0559ba30188482d71892c16e08c4170422ec878ec20a7a11810bbe204b807d93021d3ff7d7631b634d093f52159ee4850b110082099879d56094604bc8757196b9bdc714b2ce2c858401c450e1150c851c7206845e8816c280a352306b3a16c7280b2420994a70478b087cc859b02c15ca494de0872248a00422b4200b143c0395583c35c455407a21ee8c730dad8ea4a14489a9eaa5f032763cb2651032d2c4442834c4a58b5af208d7181e825040737d02a076bab0a0fa203678b09548072dc10b74560f204e895eb6a9552231f98d35d39c2c0d02dd144af9a0d0088ef86c8909354543c10a0688766421430350c2130130393ab404d156c238093e40aa8ccc15dccd06d82825011415a7f317997a94ab23e64a12324d8d61225278088d14425927090b1320e15009b42026c32d2e480a95968c84bc217a93013c1253dcfd095237cc0712c760507589a80ce49b842303180c08bd401a7847c45a1d4854512944406667a3eb934d42a405312811891199cf80ca942cea0445159751e40cf562cc891344330027c691d24242468c44aa40d33c5947418d21bc90649190a27aac7f761a70a747098002115da4654008a0d7f2a028dc897c4ac3c1b090c152400e94b726a0498425468aa51eeb82079aea80adb4525da0a449053277230695fc065d0db6b03c09e68253160a762109754045cc59c7a98824106b320e07dacd8f4ca8e0402108e1c0c052391732461124dc0012c123512c1808360e77a1030003c060d50b2443b1840904f4ecc6b20092c88248a99a9b8d1b14a04c0407ba2900820c3408598cb8c42080412604438094092cb5584b88ec7875a9355d7d494581484b39b232e38411203ce8c9955d9220d41ea0f10cc0f0834691608037a475221c0836b31c2d20800384dc1041d4690818c5fc500cc45688405570f1f0e21d40902ade8180115 : Nat)

theorem tree_12_07_zero : tree_12_07.getBit 0 = true := by decide +kernel
theorem tree_12_07_cov : allCoverEven tree_12_07 12 6043 3016 0 = true := by decide +kernel

def checks_12 : List (ℕ × Residues) :=
  [(6007, tree_12_00), (6073, tree_12_01), (6029, tree_12_02), (6067, tree_12_03), (6089, tree_12_04), (6053, tree_12_05), (6217, tree_12_06), (6043, tree_12_07)]

theorem pass_12_ok : filterTreePassMulti 1847695076089782340466598479471 checks_12 5999 2 1 [] = [12, 13] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

def tree_15_00 : Residues := (0x3ba787a6e56bfd9f82e5da7373b7f1f1e7f36fed7c379eb54ebfe6341d06dd80e45745cef6df3e8a3ccfa57e6e5f52bf45acfd6e14bcfefcede575dd3effb2c2cddf8f8fffed2eff7d3bfe4bf5f56f9a79a96ee024f9fffffc597769a64fdd08c72f2a74967a59bfa4bfc7beeedb2f8beff3efde764e86f1d7d3afe26fd5fd8f7ff0f9be7f39ecf8afe36e9ebee7fbaaef6a17f57df3e556d6ae14829e6adffeff9dd272eb634fbdbdf5beb4ff74ff93e4f1ab97fe79ff583bf02fddeabdab672d5fac7e5476b7eafbdbf91d06af78c7a29a27551cfc9bfabb28afd9cdbeb3be0f6eec9f122fbe51687163b757f393abcee97aefafdef7d626d9cb3772e7d56b01bbd51b9a74fc37df506f3c74bcf547edaba99dc4f47d6d45adf65221c99ddd8f08cfffbbd1d4f67ef7d384dad8b96f569f8b49fdefdfbc9ed972bdef772d9befffce163ffb08f2ed3f3da597da1bab32eb3e69ce8f7b1f7ee563dd97bdce44e96efb3c8fa2abf1c5fdf2cf4a2c98f76175adf1d86ffc6953b565f459a2fa6adca963ff61b8fb5ae86ef193452f34fbfa38fd545f13cdf76972273bde9bbc6a77ef8def173967cd74cd5d85be9a5bcfcb74f10dffc6873fff7d9b4eef7bd4e9b793dfbf7bf92d1f96af69d1b5b21cbef7e6f2b8bddfff310f1bbb993844a6fb5a2b6be2f23b995d5b7e2af3d2e3cf60afbec3f2e59d8abdd80d6abe74eecd39b646bef7bf5f75e9773d5c9cfeaedc68e168a7df448f93776f07dcd7db39bf514dd5fd93f38aae45945e31ef560b89fdbdf57ed6e2a7e35fab4e6d5bd57bbf40fdc1aff9e7fe9d58f27c9ff2eff2d7dafbdbdf2c6d74e4bb9ff7ffb56794128756b6aa7cfbeafe856f755dfe77d7976c7f51f379cfe7d9f0ffef1bfabf647f5cbeb8f61726e7bf7cff7d1f4db777de3fd25fd9a5e692e54f4e310bbf26596ee9a3fffff9f240776959e59f6afafd27fdcbeff74b7fff1f1fbb3434dff7cbbaea7b73f7f3d2876bf35a2fd4afa767ea5f33c517cfb6f73a2ea2701bb60b82c67fd72ad79ec3eb7f6cfe78f8fedcece5ba741f9bfd6a765e1e5dd : Nat)

theorem tree_15_00_zero : tree_15_00.getBit 0 = true := by decide +kernel
theorem tree_15_00_cov : allCoverOdd tree_15_00 15 6091 3039 0 = true := by decide +kernel

def tree_15_01 : Residues := (0xde3777b97feaefafc239fcfdefce2d99db6c8f7a7d6eeedd579268cc9d7ddf6f67e77efaff5bd4ef6f1fa77f7f762d532fc86baebeecd734f69d3aedbe8d14977ff2773f8bef4f3fbd604f7feee3ddefd34a73fe9d553f8a8d9bfdda8c7477fd7f58c2fdf79fe91e762fd5d24c1af8def3bbe12fcc17ee79bfedde197757feddd90f5bc3bfccbfe8f87a9d0ef623f57a707a5147bf34fdf5a477354bab7f1c6ff9f5676d2fd9dbce67c97f3dd6fb9f7febd37b5fd7edf373df154e4fb6afabceb5dcda036d6f54dfedc5de846d532d3f88b7df0ccbd6d8d69cf1effebbbe7fffbf9df436b9145df5eafce6c5de73ff2f969cebf18fffbedfa77cb19fb4bf327e3ec3d6b17df98bedcabfbe3bbff4effe193cf824a3236a3b5bedded7e7a8f58a27ee5ff676a98fe7ccf77ef7fc6ffc7f736fd6fe5598ef67fa0363761ee779e01e1babe846f92e9feeefdcfd7cbc51fa814ffbebf6f7317bd797bffa59dede7ff07577391f702363f10fb7ff3ea7d43f609ef779fbc67a1fd726d93afe1798f7e7bbde41bf0af95f3ffb7c23f1b103be273bab83ff9edee697ff7a7af7a33bdbf5f7fca057e28f4fafcefdddfe5d27d885f5761e01e7b9de1bb1b017f9bdc66a9fdafdb3bf8ffd8ffbdfbbccf9fc655b9bfe9df9146bc579fadeedf6b715b1314907cf261ffdcbff771f7f54edf467efa35af0df1f933f4b7e634fb97edf7ffc63f5ce5a7d3ff39ee8d9cfd5ebee8a275b0bee7f7fff9f775ffde3ce5ac6daf4cc3efb447f2d32ad885ee8edfecabdadb016ceeb5cf57d5b7c9caa3ef3b3edfafeb7b2f5ffbe77daef3fa4f99cf6e6fd2db9abe7fd8e3fb574ab3b896befcb3f78a2978397abf11bdc2e5787c5ff4cff70f6bc26eedffabba61eedff679dfa0cfd21f773dec7d60c92eafd1b9e25fe7befd0c6bfaffb8b8c56eff66c547f2aae5ff394b2fdeef1ddffbc81af7f3cbdf47f3b93ffba4a2c5f6dd72e5bcb3acddf5d7584fd32ad1bbfbfb97e3dbdcaf6bfd7dfb9f9bdbeefae4cc5927aaeddddaf97bc4db6e66d1cfdefcfe710fd7dd5ffa77bbb1ed : Nat)

theorem tree_15_01_zero : tree_15_01.getBit 0 = true := by decide +kernel
theorem tree_15_01_cov : allCoverOdd tree_15_01 15 6053 3020 0 = true := by decide +kernel

def tree_15_02 : Residues := (0x17fe05979b05606d3efb4ebe69fc94d7d7bef8fc3ec83dfebc95e2f0a63a5f776535fca4eada7f55f230efe139f3d4f6e58dee98bfdc4f4fbf9c3faadd7f17fba996bdf9fdbde07bf6fa7c14ffd8dddfe73f71d1370fe21d7fcfa03bee757fe29b74d5dd887d5f286d1d5cff586acdfe9febe2dbbe5194695cf6dbcfaf69b11efb8fc4ffa2cf63eca66ce89ffb4f7549561d958b3d6a93f5e6fedb55f6fa9197ed7ff0c4ee7fb88fb325e47fcdd5e6c56633dff657b71dfd66ffb6a7fc7b97bb1712c7abe9bc04e2b79e3abecd7eeff5fef571b4eedeba1d55d37fdf93e757fbc783cce5f3773377db51ffe06f9bfb570cdabd4c397debde45f34f0e1e45b6b225fdf7ebf9cdf6fdf6ae1bffff2ffe7ffbefc763dad8f9d44a654e2acbc7d17d74edf2e7d6577a911f55a207ffcfbadbef8bfcf8914e57b7f9df37eb327deff76baf990a893f36d11bbd71d7fbd75c0f6fdaf7d4573aeb56f6b7fbef9fccdece88c6dbbc99d56aefb775c67eb190396323f5ebbaf27819438ff2579ea4ff1c2981e4f5dd7afc4c69c098d7e63aeedf756ab993ddb6311737b33f9f7dfed6f6ad75cea2bef5bf6f03aebdfeb8ebdd88b6cfc915099f5d6eff7be4cd7ecfb9fedea72891f3fd1f7db5df3ffe045aaf8895eea6be74fb72ebe8be3d35472a6522b9f1b5bc6e3f7dffe7ff4ffffd8756fbf6fb39fd7efbfa44d6da27870f2cfa27bd7be9c32bd5b30eadfd9f607ff8adbeecceecfa733c1e3dfeae7c9fbfecbaab85d7b772d8eaf7faff77eb37d5c79ed47203d97d5e348e8dde9de3fe56dff66bfb8edea6ffbcc66a367abb3fe27a4cdf11dfe77230ffeb7e9895f6faadb7f67afc956bcd1a9b86a92aef2dff917366537c6f345ff23f1df788d96f5f3db6f3a96298a7ddb47d7f97fb3561aff3ab8b614fabe11bbab2ed947feae77dc05f3feb847f0ec8b8efce7fbbb1bff283e5f6fde07bdbf9fbd6995dfe8febb55fc39fdf2f23bfd1977b1a76f2bcf9c87f70c4faafe5b57253faca6eefa5c650f47a93d7fbc137c3f1f7debeb293f967d72df7cb606a0d9e9a07fe9 : Nat)

theorem tree_15_02_zero : tree_15_02.getBit 0 = true := by decide +kernel
theorem tree_15_02_cov : allCoverOdd tree_15_02 15 6067 3027 0 = true := by decide +kernel

def tree_15_03 : Residues := (0x5ebded2f74ae13bb247dda1cf97ce7079e3acfd3cb5bb67e0a7bf3eddf5bbe9272e8df4baf3c1e40bafd7ffdadceb964be795bdbef83e5a3df7d97a25ddf31f3aff7ca2fff2c26f6dd566bc652f79e7dfc6dbcab77650f7fbbeefed8f6fd99bdf3b37f9106bdf0021df99999d8c3ecc7f757f35fffd6d65ae7c73f36251db9ddc76ea36a7df1d7faf3e37b9fc9ff6df9e3bff5b7dfa3f77dcb6eafeee6d737dacdf9fddfd36475c4795bfafa355fd49a9ff4c53d28af27b4fff293dcf59de12e679274a1ded733fbca7cdf5b065457b3bc7e723f77fe72e3f3e67dffad03b59ce76f537211316567c53f61e0b71b6fa3fcfaf997bb37eb38ffbdf9a96fc8f3affb7eebf0c2cf3f731b2eb76dfd9c7abe4efe05737fbb9ffff67fe7a66eb1df72b7dfea2b7add3d3aa5addf6fdf7b28da47e60d77f94ddbb71c33ff9bed2597daf7f3fde5dbfdf00ecd3dddc7cbdc832c80e6acda6decfbc92cf3aff5a1759464f1fb39439b7fd13dff9d712b6911be6b33bfcb0fc6dfb5667b7fede66adfb63f0d3fdccd67d8896d48eb9ffbc8bfed9c29cdf8f2629ae85aff5cf3493df37b65b35670134c13bd3e3bbbcb3700fbfdba7bfcfef5be9a4b7d9ffcc38eddbb29feeb067e25b14defbf6fbb5a55cbcbb5ed457fbed4efb8d7665e7fe6ffff9ddfecea07f727d5e39bfb6ed74d8cefcf3430fd77edff5cf13f6959fbdff1cd7ecdde99f5f3fc5f6d8ed0786fca3e6a68c884ecaf6e739adc0b5ffbe67cfc74e7feefc4e7e3dcdea2a60dafb3e53dfcceb7b852e49e67487b9af3bc94fff2de4f514bca32ff9592bfaac5f5fda9e23ae26cbfbbf9fb35beceb6777f576d3beefc5fbedaffdc79fb6ff93f9dec7cf5feb8fbe56c576e3bb9db8a46cfce3e75a6b6bfffacfeaefe337c31b99999fb8400fbd6089fecdcfbd99bf6f1b7f77ddfef0a6eed53db63fbe79ef4a63d66abb6f6434fff453eff5cf8cfbba45e9befbc5a7c1f7dbda9e7d269d73b5bffebf5d02783cf5d2fb174e497ddafbb7cfde507e6ddad3cbf35c79e0e73e9f385bbe24ddc8752ef4b7bd7b : Nat)

theorem tree_15_03_zero : tree_15_03.getBit 0 = true := by decide +kernel
theorem tree_15_03_cov : allCoverOdd tree_15_03 15 6043 3015 0 = true := by decide +kernel

def tree_15_04 : Residues := (0x69fa17b7ff0bff849dd67f766adc5cde3a57fd67ec7ecb9e877a269be3d7dfdfa576deae1717ef3503b6fbd7d1bfc4f3bcfd6d7754c513badf75fab6fbcdda6d476a2dfea97fee8efbcf56a99df17fa2de9954bdeb8d7d836bdfb9dd7bebe5eecb3bc1e211dd9dff66ffd197c894edf9967b2b7f27bf825e7fce18d2f3fa77be0d576ed3216b59d0267ff3f83c2ef0bfcbedb72dfbfeb5f749e4625b96bfcdfdc37fa37b3efec0d6e4fcbd57a0f47edfae27f97adcbeaf01e07eedef7bd25eb7338bd9ab92e13f6cfd3afd06d971f49e3cda6f97e15eeb7a4efba77de67f1898f7eef4b7ffcb1197bffbb7ffeca30d9f8af2bfaf2ff713bbed4ab5f5c874cf7cfd877eb3d8dafc797cd7a9915cd6aff47abf955cf1da78275e59e0f2a94d1fc1ff4ca16f8ca6b565fea1fbe76d13ffb7f1485fa6b5daf6ccc65b6b7f9f72e4f4b9ffeb3c816f87ecdfddbb91becdf7eff98b77eda74ef4fbbe6ee02e1df5da77c7bbb7faf6f937ee9766ef7fef72d9b5bd26fbd568b5b7168edad16abdf64bdad9b4ef7fef766e977ec9f6f5feddde3ee5bafb87407767ddf2f72e5b7eed19ff7efb37d89ddbbfb37e1f6813cd7ff9d2f274ef9fed6da63336f5bad65fa128fedffc8b6e7df857fa6ad6531f68532ff83f8b2954f079a7ae41e5b8f3aa9fd5e2ff56b3a8995eb3e9e3f5b1bcd7ee1bf3ef32e13afad52b7ddc8eff4f5fd4f51f9b0c537ffeddffde988d3ffed2f77ef1918fe67bee5df725ed77a87e9f65b3c792f8e9b60bf5cbf36fc8749d59bd1cced7a4bdef7b77e0780f57d3b5e9fe475fb7e2f05eabd3f276b037f7cdec5fec3bfb3fd69da462792efad7fdfb4edb7d3fd0f743c1fcffe640b9ad684cb76eab07dee5fcf4b1873fe7a41fde4fed4de699fb72913e98bff66ffb9bb884783dcd377a7d7debb9dfbd6c1beb1d7bd2a997b45fe8fb9956af3df7177fe957fb456e2b65bb3df6d5faefb5dc8a32aeeb6bf3dcf23fd8bebdf6dc0acf7e8e8757b6ea5fbfbebc7d9645ee179d37e37e6bfea5c7b3a3b566efe6bb921ffd0ffede85f97 : Nat)

theorem tree_15_04_zero : tree_15_04.getBit 0 = true := by decide +kernel
theorem tree_15_04_cov : allCoverOdd tree_15_04 15 6011 2999 0 = true := by decide +kernel

def tree_15_05 : Residues := (0x8be16ec78dcb0f36e95d7ed7bfc54a96dbddffea2be5b3a583c7ffdfd1aeff6cdc188fdd54b92d77aae3dc3fe879657e33a1385bd78a3f757ffd56cfdb33f7aaf6becf49a5cdeffff3ffe5cde3b1cff766db73f74efa170f735b16f7c99fcbc7eeaf7c7c9e2a6b8bfe7aded5eeda0575fe1d1df3aae0dfe7035ac7ddee7cb3f3dbe54207f7fcf9fdc2fe67e7b973fe05a7b97d4fb7f7de479d3adfbfbd5e61bafc3b770cffad4ed77c3c79fd7adb7cd6ff1bdb6d777d03b5f7fcb07f4fd7f565ea302d21aa4adfeabc3fd5f9a8d7ea779bf32cbaa69db95591bd78fcffae54b7b4eb5d74e16f777e76b3787ef646e5f3ffffa15edae3f5e6363154a2399b474f31dafeb297db7d5a74b5ca702d3b9bef3bef9d13eb76e2ddedfd2573dcd709de87bc26fcdd3cf6f56821ad52e0fbca4f75e1cd35d9f99e5c3c6dedf6827ff5679320fa79b5edb7b1dbc0cb5bd5f482eefe1dbb59d2b0b9f927db7b57f46dad9fbf9bbfd1ff6c02bffda70163fff5f7d77f199279559ffeb6becdcfcfcecdf5b5ffe6aa792663fbafbebfff1a0396fff500dbfe2ff767f7e6d6d8bfab7b6f927e74352e6b76e1fddd04beaf6b4c0f6e37b6deb6797c13279abff905beded8f0e9e67e6eb2ce1ebbc94f7c1d2ad6105abdbcf2ecfd90f785ee43acef3a92fedeed1dbb5f22e7df73df6772d0394eb4b96afb6fa535fd6e33cb8b667114aa31b19ebf1d6dea17ffff3e9d89bdf87b35b9fbbbda1cbaeb5cb7b4a9d7fcfc7af626aa76e59574d33f67b95fac567eaff0f55fed495612d0315e9abfafcbf834ffbeb702fbbadb6f63fdacfb6d7afe78f0fbadcad7fcc3bb70fd7619eaf7f7ed72e789efbfb7cafa779681ff3a779f99fd0efe7cffbf810a9f6f3f34f9deef8d6b039fec1d573ee2e1feba816ddeaded79ff475951e4f8fbd5df8f4fe64fbda36b3bc3a17dcbbf3b6d9bbfce371ece9fff3fffdece964bcdf5bd57bf336fcdaafffabbf147af68721731fa9a785ff0ef1d57bad274aaefc460ecdbfdd62fefff8f0697369f515ffeef6da54a8ff7adfaea5db3c34ec78dda1f45 : Nat)

theorem tree_15_05_zero : tree_15_05.getBit 0 = true := by decide +kernel
theorem tree_15_05_cov : allCoverOdd tree_15_05 15 6073 3030 0 = true := by decide +kernel

def tree_15_06 : Residues := (0x59ea89bffce8f9dace5a6c3eb9d0dfd639196dcee796cf53f597eb7dd2ee26f53a78eabb7edeb1747ecb1fdf8bf347fd1a5effbc9b41f6adf372f367dae3fb725f7f92ed576e637edff77adf7f554053d56e2caeff8df74639bcf1ee3de64cf74acd63f7f2ddd3dc46fa9c9eef1ce9bfb82d5372fbb7ded0337bb39f5ef3f73d51f2ff1442aafcc54f9855f0df287abf06bea9dcfddbbbb27d7739a8efbb573686f8ddfaf5f69e9df5fbcf2359c3eebf27f17e8fa749e507ecf7f9fdfdb4ddbd8c4878bf7bfeb2dd03fdddcbfe6913263c2fd5c1f9373b6144d4f969987113ff7bf11fbbd43aeababf30dbbf3bed552d18fed64e579bbe536db8d9fbedacebeff712ad1fa5b5fcdcf47b4ffc7b79f61cffaef7d7ce9b7addf627f877e55fdf5fc8f85ff6b571ebe7c351959e9ac36bf75cbfd55d27ff7fff7254b787fbbfd24ec2a55e8f9950fbdc5ce4ef645ed3b5c1de1fdd8f1dbfbd7cc37ef8fe87ac49bfff7919adf0bede8f2ef385f9ec6dfc2eeeb05a50d11fff66fff88b0a5a0d77743fb6379fa1cf74f17b7d0fb5989efffd9235e17f1f7ec33ebdfdb8f1bbf87b83adcb7a26f7273a3bdf0a99f17aa543724bfddfe1ed2a4efffeffe4baabfd3aefd6c35979a98ac3e7d78ead6ffa1f13fafbfaa7ee1fe46fbb5ed973ebef75ff386f9ede3ff2de2f3b3fada5f8b548eff7d735b7df9b1db6ca7dd9ea726b7f18b4aab7dcfddb0cfd5d575c2bddf88fdeffc88e19969f2b2286dcec9f83abf43c64c8967fd3bbbfc0bb4d7fdefd1e1231bdbb2dbfbf9fef37e0a792e5f17e8fe4fd77c39ac4f3dfafb9796faf5fbb1f616ceaddf7159ceebe4ddddbbf3b957d60fd5e14fb0faa19f2a33f554228ff4f8abcefcf7af9cddecc0b7beddf4ecab41dfd9738f779395f623bcbbb4fefc6b352ef3267bc778f3d9c62efb1ff753476abca02aafefb5eeffb7ec676eab749fefa4edfc75be6cf4ecfb56f82d93dff7a58bfe2cfd1fbf8d37e2e8d7b7edd571e5caf64774bbed7e9afcaf369e773b6989c6bfb0b9d7c365a735b9f173ffd91579b : Nat)

theorem tree_15_06_zero : tree_15_06.getBit 0 = true := by decide +kernel
theorem tree_15_06_cov : allCoverOdd tree_15_06 15 6007 2997 0 = true := by decide +kernel

def tree_15_07 : Residues := (0x51ef7863bbfed3d7fefceefd6b7ad6bcf891b5669cf5fd4fadbedd7ef3e9e1dbdffd7616b337fbd3a8f72f259bbd338fb8f7fb3415c77fa2dbe5f8575fb7bfe7df53693fec5eb5a28585655ff549a9e59f8ffa577679ee9976abf397f220de77b5df36ef9cbff7b977b24651ffcf6d5f4d9fbf4a424ef53463cf7beda67a6fccd5db89e1e3ef57316c7fbbabfcde9ff0a395fbfea22ebddb0247dfcce6f5c5bbe6f7ae6e3c2b04ecf9e67f9cebbffda65e765d1bb07fdbb57f1f4d530cfe7c917f2dbe9cf7cfee9d7fbaa9ef4ea7f6aa05f7f6eae7f34a7c3ebf736f2665ebc7d5a43ffdfb55a2116bd5def2824ff5bcaedcff7d77bde4b4a6efb8bb2aaf79bd1331e3b3befc3edfbfafcfbe546bfa9f1fc1eff94b9d5f433e7b60ffcfb7c5d9ffa7bcff7fccefd9074b77b8f7f65bd6b06fa0e408d5cbcdbf1dbebf7a6d057b735716fe1536dfdd772cc9f8fb9fadbc7b9ff4fd7892796bf6fd3b3944edf25fbf97f7dd93ffaf9a3e554afe5edafeb5c8defa5cd713fe1ffef399399c99cf7ff87fc8eb3a5f7b13ad7f5b7a7f52aa7c59f5ffc9bbefe9fdfa4fb7229cdcbf6fd69e491ebf2ff9de3db5f9df1f9334eebbfb6ca87f68eacedea0b65efd7db8fdb3d3ab102705f60d6bda6fef1deed2e09bf733feff3de5ff9ba3edf3ff06de7cc2fab9d29ff783f8f95fd62a7df3f5fdfb7c3f7dcdc78cc8bd9ef554dd1df7652d27bdeebeff3b753daff2414f7babd68845aadfbffc25abe3d7a664f6cefd7c3e52cfe7576fefa0556fe572f7955dfeb977f3ef397db4fe893e7f30cab2f8feaddbfe0dd8ba6e7a65bffdd739fe679f3720d43c7675ef67dda3af6733fbe240dbbd74457fdfa9c50ff97b3fd5ddfe368ceaf7c78791dbab33f65e65b7def3c62caf724252fdf9b2fab6f3ff8a624dee9deffd39f76cfbadee7b044fe9cfd56e99779e6eea5ff1f9a79592affaa6a1a145ad7a37fc96cafbe7fdedfaea1fa7db45fee3a82cdfef1df1ccbdd9a4f4ef15cbdfeccd686ebffbdb8797cf7ebb7db5f2bfaf3966ad891f3d6b5ed6bf773f7febcb7fddc61ef78b : Nat)

theorem tree_15_07_zero : tree_15_07.getBit 0 = true := by decide +kernel
theorem tree_15_07_cov : allCoverOdd tree_15_07 15 6079 3033 0 = true := by decide +kernel

def tree_15_08 : Residues := (0xda9f0deff7dff3cd72fd7def73fee7388e4ddfccbc565b761aafedf774a0630be5f5597d2cbeaaad971416f7f26d65eef254f91ff13eeaf8fec6cb1f5ffeff5f65f1faffb874ffb1c0276dba7c58f9f53a8dfea65e5e579a957537dfd6d7e77e496f73bbd5ff85ee7c72a9ff15add1abd4e59ad4bd3b1e7f568db348bb6e21f8873effad5c7fefeef7d1958ef06d97177dbf1be6f1b9ea6c63f96f1f7d90a8ee898efa2ddfbf5b9ed2bfa49550ef67ffcdd3bfb57763acffe16b2d5bdfddaff5c2fd5e30cb78e553ad806fdf73a3ec6defbf40ddfffdd7117b7875f4cf687ade56d36ef7223bbc79ed6d73e37fbf7dabcfcfb7737ff2757f7e7dd64f4f6eef7f6bdf2b1672b1e1c67f3e860564e7edf7ff774b1f367efc89e61e2f0a598b70dfb78b9b0fdb4ace2fdbc9dea3b4e6ff7f5efed765dc576aab309b7973fee6fdf3fdfbb764b2cbb2efff4e3d29fbeee5fe5ba93ffdf2b1c9506f7aa25e3babe9aefd5197507365be6fc71872f8b16b573e03ff9fbf9f7effd719263affdfbe7f7e7ff01f3ab5a347d38638fd9f69b382ba62afdd65f5771e9157bd82a4e353efff25769fe9ddf7e52f1cbffdd374d349bb77eff3efd9dff3a7b6433555ba8ee9badfdebfbfd9cb715ee4f6fd1cd4b6fc36747b7ec3b466943d1e19e44fdf9b3e34bbbffbedf9c9a8185f3f98e1e3539a353ef5bfbdddbcbc9aef9fbfab93ffb3bb7cfcf56fbf7fb1f3adade78f77113bddb2da9ed785bccbeb87b7a23aefffeec0bf7ded8df173befd806d72a9c7b4c31eafd0ebfd6efef6ad35a1ffcd71bbab7f72ecfff9bdc2aa497f52de76bf7eed17dc645dc5426fbe3da7f18d95e763d9f63f6fba3a6d83dc6a62fbddfdff8ead7fdf3847e11db744b36c5abf9e372f4ad669caf562ed6a3fe5538f9de87feaf773bda49fb9fadafefb2baa567a9e9e995fec572be7c68f976db900e37fcb877fd7e3e9bebfdffebe34d8dfc7d5df23fe27ca93dde9ad93fbda0a3a6d555f4d2fa6abe9f431814bbbedfd561bb69a8f4cfeec9c4739dff3bdefafd3acf3fefbfdec3e56d : Nat)

theorem tree_15_08_zero : tree_15_08.getBit 0 = true := by decide +kernel
theorem tree_15_08_cov : allCoverOdd tree_15_08 15 6037 3012 0 = true := by decide +kernel

def tree_15_09 : Residues := (0x1ef63c577ecb6cb972d7fbc832b77b7f8d84c2ff5ecb235f034ab5cb28cddc2577d1e16bd1577cc7c78f58f34e9be9ecafcd3aeb19b7bffce8dfef7d7f3df0affbf6de3df496fc7e9ad6d6a2dd2f9b3d75456ffd169375bcf9abff57374e9ecbf7f1ffe5f6ffaf8644b23b4eeddb9df6747f0173b39d6fddf9ece7ccddf3e6dae727de7a973f7b5ea79f1bf57b56f95edfce983c2f5be3cdeee0bfe5db9be6af897b7eb4fe15d4bda456bddfb3d96dfcdbf949c775b4ce7fff2df9ff69c02df9658f5e9fafdc9ed9b5fe9ad2c595dd2ffed70747c57f51a3e4cfd2771baf777b5af9830fbb11fbff50ffae8bdd42abb3ff23e42f677abcadcd8fb8ed56fdf3fd66eaffec79a805ebc3d15fd9569eb6ff055e3d46dd0e89f523b5fe7f7e2f99be3bff3b659de3f908c26fc4f3e982a59572dbbacd7fef7a65debddd7ab9181eb1bea87fdffa9aeb2cfadc71f8a755f47cefcb1471f9afa5f7bc6fa95b942fb1c60cdbc5827cbfdda727bebbc9a7fe551fe72bf96a67b3f7547acc6ade6fd9ed58cd78abbf37995a7f539fe2a9ff964f75f79396eff4f9068f6cc18e37d0a76a57d8f7be97d67e38a34fdcf8beab947e38ed7cd35d657feff855f635e062757aeef5ee997bdffacd776d3aa695065f3c8fd90c427f1ee69b73ff71f667d1fbf9feb712be45c2ed8af1ea83fdb5e5aa6fea2f0f5e805678dffd5d9aff3efdaadc77c6ced4f57b9bd09f13ff37550aef45d7fc2bff7e2377c3067d6b7bbbd763b92fcc9f162bfa8f8b83adffd2eea68d2d65feb66de4efd7e5ebc69a7ed00e5bfe7ed3fff9ccb6bb8e4a7f6cfeda6f37eef5a896f4aea1fcb5fb7a47d59f676e9ff41ddecf1f6bd0f065cfedea7dab7abf63e795eb7bf3a579ef939d6d9f3eeccf9cde7eefdae7373a03f8b9bee76eddcb71348987d7fdbe9ffe3fbf4de5cbb3abff567cf6bb25a2ffda8abaf367d2ed15adad65f8fda4bef1edbf7fd43ef3fafbdfec5cfff7b6635d72cfd4de5f65cb3c6bc78f8cfbaa2f5a1e2fba90eecc534eb54b03eb134debfd0c86c7fb7bb5304f7fad3a74db4dfba8f1bdf : Nat)

theorem tree_15_09_zero : tree_15_09.getBit 0 = true := by decide +kernel
theorem tree_15_09_cov : allCoverOdd tree_15_09 15 6089 3038 0 = true := by decide +kernel

def tree_15_10 : Residues := (0x3de3fa6e6731865ffeef8a7a8b4b7eec4a7bfbfbe360ee2fe9fcefbd8d2fbbfb11aa5bf7abfee09df552b7f7b786d930f7bbf1355af8d9971c2fcd46bc35ece3ef7fdb7d44daf45498188fe01dbec2fddae5669ff66ffdb3d7cafbb792e735aa75abfdc15a9a7afeacec37b04fb2874bfdfefbee3dee71fd75e4d25f8b88612cbdcab8fb3ff7b6fd9fb21bec79a875f5ebcf1ce25f7fcf365b544d2ea62dfeae7e535fd8a8175de3bf2dfbf870b8b4dc874d30e7d26c9f367d6bcad3dfe63e3ed1fad7bf9f7b778bff08fbfdd8ce6d5fc505bebcf87fc20e5af49bae18f70f416edb3d59faff23bde6ff7f6a86b6bbcf2dd1beb57bf07ed749b7fcfe7ed5c7bd53f6d3df32ec781ecdf385edcf70677e0f68eae8f13b25f15235ff17f53ff99efc3ce07fbe3539afafce57f7cfe5bae762bcdc0ad7ef45fb8737c6fe89f0cd7df6ff8bffff3fbc58f7e5a65fdd47eaa8e58bc1ffea37fbbff65f4b0eb0977fd877e4ede1d627ed3fc9ad9bc67fcff9fdf8eeb387e3a57c6aff8661ff563ea5c7e1cd771fbf9ff3fe63d9b593fcb7e46b87b727ee1bfee90d70d2fa6ffddfec57ff83d1a71557e2bbfa65a7ef1a3dfcffffd1ff6fbeb30f917f63ece1dfa2f7eb503b3d46e75da7f3efea73f5f59cac7dfe073c3f799ffcafe8ffac4a8fa4dc8f175716f07ee60ef3b7a1cfb3781e374cfbcb6fcabde3ab7e7f3fed92eb7e0fdead7d8bb4f3dd6d6156feff67bdc4ff5f9abcdb7682f0ef1875d92f5a7043fe1f3d7da0a3fab6731bbfdf10ffd1eedef9fdeb5f8b7c7c67fbcb53d6be6cf9364be70cb2e13b2d1d0e1fdfb4fdc7bae8151bfaca7e757fb46574b22ada6cf3fefa4738f3d7afae159e37d84df9bf6deffcdf1d53bd348611d1fa4b27aebf8e77bc77df7fbfd2e14df20dec37357f5e595a83bfd5ae55ace749eddf53ebcdbff66ff966a75bbf437db807f118192a2f5b22bedbfef7c737ac3d62b3f438e99b1f5aac8fddef0c9b61edefed4aafb9077fd5efda5588dfddf4b1bdf73f97f47706c7dfdfde52377ed2d15e51f77ffa618ce6765fc7bd : Nat)

theorem tree_15_10_zero : tree_15_10.getBit 0 = true := by decide +kernel
theorem tree_15_10_cov : allCoverOdd tree_15_10 15 6047 3017 0 = true := by decide +kernel

def tree_15_11 : Residues := (0x4efd6bb7b737b6cf9edff6756b379025cfaaedb2c5aaf49ef93b6ff9e56c87afadfb365bd27cd447ffbffc8f77d373fd69bfadf4bb4539eb6c9cf1a17c9a8bef5dfdf365c83c1dd6fd8ddcf9767776affd72ef96d0f9963d3ecbd4777dfdbfd6dfcff67d7ff17f6ff49dddf59f56eb8b399709fbdc5abb4ebcce9de066b6a2ea26f8fe4ddbf1f1f29dfd7c7bf934fcfb47d25efb7b6d6b5dfff6ed7ef25b6c373d7fcf7b3b7bafd63ffbe9cfe675df3b7bd457b7b93d6df997ebfc4fbdc3e9d766de79bd6595fb677e95effcba0fade4a3dedb9cff9297cefcb55dc5bea9fbebebe56e3bf5c60fe371c6bdfdc7ceaccfbb6af6fe3c5cf8c3db15c49d51fbb5edddf7bf71bec537fefdbf8dde9eed85f9a1dfb87ee39ebb9fd55faf4bd19afc814dfdc78bf8d9ede1f755d6f1353ffbd79af33eec3235d7adbb6fec7e8ef4b653c946b81cd1a5f2b1efff5193228bffe37ddf75dd7cffa9ffc77bbeb8bfcdda9e517d75f277f22ef4d9d4e5aed5bb26e2abe73bbe3dec3af752bbd70def1f7739f551d9376add69cae6cbdd13fb93ebafa29e56ecff475f77b8ffe57fcfaeebbeefb1fff4513262bffde353e962ce0758a4f29b4bdc5f8dfdb76d7aeb130ddf33d67af7ff2b23daeabbe1ede6c7f478efeca04fd662f4bd7eaafe775e71df877ee167e86dde5eec7f6fdffb28df63bf7beeedeb77e2ae48ea36f0c7ce8f1fdbd5b77ccd5cf8efef58e3b1fc18ebf71da9f5f5f7e55f68eeab4fdcfa527fce76def149ed7c174ffdea5fb9b7ea69af679ed9bae5f0ef7c8ff5fa67edaf277b7a8af7b73eeb99fce5f7ff1afd77b737bcffaf3b0db693dfaddbffeeb5adb7b7de92f8b7cfcb27f78fafee53e3e3f6ec9fc7d915d15b5981ee5ccf5cb7568ef7e43a673475dabe6beeee4bfdbfa3ffaf9bfcfedaff6fefbb8af4df2f1a67c2da7dd3affd5bbb9ba7ceec6fdaee0f04e9b3efeebdf4564fa163ce4db5e728b74bed7f65aff3b2fbbc4fff7ff88acf92f69b37ed7d784da9e7fdb727de4bd568d36dd57ce9027b35ab9bfede7cdb7b3b7b75afdc9 : Nat)

theorem tree_15_11_zero : tree_15_11.getBit 0 = true := by decide +kernel
theorem tree_15_11_cov : allCoverOdd tree_15_11 15 6029 3008 0 = true := by decide +kernel

def tree_15_12 : Residues := (0x165a94e74dbf5ade6df2f67b7d3959bd6fbbe3b39de88be21dd828cab634d7b9cf2bc70d71fcaffd0acadb132dcae7b9e53befff87f7be9e075cd3abdf8764bcd1fc57bd6fdd296d70e3b1a1d377faf39cae9fffed7468bdf0fffe29ab521f7d777b1b45bdaf639ef86fef8aedddfff3bb57f2b0fdb7fef2ffd6f47b6fc1ff6f2ab9436edc2b9fbb6fad7a9befd7cdace506737f73f6ebf7f6bef779c8fe9763fabdfdadbbf1fc7d4dfe84e0f71fa844ded1e9c79f0984fbd2dd62f5bfe9d77383f9fb1f1f57dfbfeb5e789a1828baacfe6cb311f6763ff4cf9bce7e37cd093faeefd326289fc70bfdcc7d556a6416fac1d97025fb7ef29d65d2b5cbff5ec6379d59b4bcce7ff1667bfe6779f58bf7e8d4ef7febd8b98d87f5e34c70cff5b6f6d42f9f91d0f76c5951bff5dcec5de89458849fdf77fd3edbf30ff32fefdbdbbba7edff0f4d71c6cdfbbdfd1b66f72be3f08fe9e9af9aa9d67dcfa8fc37f70b0a6f7860fcf019b6376ee16b77f63f2b6c7b72caa3bf5dbfa74c6ecfe74e3ae6cdb7b0cf06ccfd99d93f7f461d7357fbfac6f607ed775fdf7dd9ae5f5ebe9d66efbefebbadf81bd8d7f7fab3ae18bfbf26e66fccd83cc37b6cd9d71cb9fcdd8cb97f6ebf7154d3b78db53f1bfbb5a1ddbb1b6603cfc187bd94343bfb0fc57cef9ae5567d65e5fc43f1f53bd9b62fef77ecd8e3acbc3fedf97776f6fdfd33fc33f6df2ffbbefe48468a45ee8dceebff62a68dbbc2e27e7d0adbdb6bfcc38cb1ebf86c6746f5ffbdcac5fbf46be7b99ff799a3ff9ccf4b66ae7b18debff4eb52e9ae53dfb7e903a6e0d7da0995aaaf8ceff438fe451932fddd7f242cfb1f9cf67ccbff1b9be2334d9fcd57450616479eb5ff7efabe3e37e7f073bae5ff6bd1aed2f7c8643e78e5e2dec8857e3bc1c85fecaf8fe3f76d6fef57f1ba5fc4e7bbdf5bfbf5dbf3bfb39829cd6cfafdf657ad7db77e750eddb0a7553dbfe0fdb78bdaffd3dffb6fc353fab773ffeeedd47dfd87de71bd6f68b637bbafbe12b5651fffc3ef458badfffe5d4e73d7fbb2e16371c3ada52efdaf7a8fe2cf49b87ef572ceb81e5f7bf87ffdf729e779d4ed3236d4d42ffd4fe3ac38f53ce77acb1b54c506ee11f445ee7371f77daf66a72fb79bd3ed9ed6bf6cb9ca569b : Nat)

theorem tree_15_12_zero : tree_15_12.getBit 0 = true := by decide +kernel
theorem tree_15_12_cov : allCoverOdd tree_15_12 15 6581 3284 0 = true := by decide +kernel

def tree_15_13 : Residues := (0x59c7f8d72ffe7cfbcfcffbe7dc9dfb07af60f3bdbd5f1b793164ece6fb26bf7b7f37df52a55f7f7eda66faffddf54fdf775d9d46d0ed8638f6faefaedc64bb6de1f7f9ff9de03af7bfb8fb2d0e1c1ef3629ef4233ccff55dde4ddd517e7b4d6972f5dd9e8fe9fb46efbab9f5f5ecf8bffbafecd7ffffffe22f9f21a21b1c5fc218bef863eff5e3317d57fd1eef294e395f74777df79d44dd3f9afeaa16a72d35bfff4b336b1cf4f27feeecb088ff5f7a2ffef357af6e7de6e9efeacdd4e5b77e44ebaf2e3fab6feab59ae98ecf5ba0e4759fedfb9fd631eb179ccf1c2dbfc6fe7adf7e9cc3d745affdffc3a3cce6afb0c2dbb2447d3ad5744e8d0ff93deff75f7f84bb2cb0b0097f414bbefeb9a92b7cedef9eda65446f627fad2cefb0b76e8c4dec0dcce6f5f6ef74bffc376bc5fcafff16f3fdf693fedbf77f76d46127dd73e91925799bff0f9d3cd69d3d5df37baeedf76769a4efdfaef93e14fa94775bb73527ddeb0edda4217fdb8fe3766fd5ed96dc7ff235ccdd9f8e4dfda60d877af2f3d717f22fdeb8b77edede379d3ddbde3a7e737eeaf6d4675b943577c3eeac29dae62b6f577ece7e5c7bdbbcb9ec7b7b7eed1d7bf44fe8ebcf4f5ee1b065bfb271f9bb33ac4ffe3b69b7abf66ec7f1dbfe8425bb70d7bbe4aceddaee295f287c9f75fbf72596e6efb775decfbabcb96b3cb9f0ffd99ea49897cebbe4862b6efeefdb7fc96fbfcf68fff53fa3d6ec3ffd2ef76faf6733b037b23176ed0df734b5fe46f622a65b79f7b73ed4959d7f7dd282fe900d0d34dd21fefaeff7bc9ff0b1722eab5cbe224ddb430df56733c5c3ffbff5a2ebc3397efb5e7f63fdb438f339e8d78c6bf9dfb7f9ae2705daf3719759ad57f6d5fc74f5d7227eeda72bb357f79767be76f5eacf7ff45efaff110d3777fe4f2f38d6ccd2fffdacb4e568557f59fcbb22b9efbeee2efa9c7294f778bfeabe8cc7aff7c61f7d1843fa38d84584f9f447ffffffeb37f5dffd1f37afaf9d5df762df97f179bbaf4e96b2de7e8abbb27bbaaff33cc42f7946cf783870b4df1dfdef5c07b9ff9fef87b6dd263b75f75f6f1c61b70b62b9baeefbf2afbbff5f665b7efefaa54afbecfedefd64df6737268c9ed8fabdbdcf06f5e0dfb93be7dff3f3df3e7ff4eb1fe39b : Nat)

theorem tree_15_13_zero : tree_15_13.getBit 0 = true := by decide +kernel
theorem tree_15_13_cov : allCoverOdd tree_15_13 15 6599 3293 0 = true := by decide +kernel

def tree_15_14 : Residues := (0x177532d84f07c9cedbea9713f3dfaff69ae38f1cfa36beb5bb87d96b7fd4bfeada57459bf67a4ce826f6947ed77876eab40074f74f4556bb2ede17beae7f823bdefc7f9be6a0eafffbf95f5f234ddf9195bcaeb59ba5f0c76eeef3efa5df0cc33fb76796778e17d7763f8bfbafaf75aed85f73feba5bda4b9bdfdcfd67d6f2469fff93a935a78ebbdb34efafe266c65c3f7b64dff5b177b19ce96257bdf8797abebc07f39e07bb7e7b751fae39bbce14fdb695afa365e2cf587fd8ed7fec69adf1993e7b9e311c3f7cfdf386df773cd9f81269f7f8576e2a4cd7daeba720d7afd12a6f92e5afffc536a12fdebdfae1d2a5d1b47767dbbcfd7f7c74f7e97bfa84ff97bbddd2ecd337855daa6854f9fd7eac976bdeeb9f2d53bffed6fdbea0d6774ee3f7edbff0327af7df47a3abc2abea0b81b9efe7b3735f335fb81dce473deabe7a3e08707ceb45f5e8fefdfd6bf5dba35ac3a900fcbd1fbd1f85dee8cef7da973258a757ded4b3d8ff6b75dfe7ccf6f55f9fd79ebfeae37c7f1615fef3dfea1a3f8fb1d5ff5e7afe7eabdbccf9feebb5bfc6f34adefab946933a56fbdcc5dee87e2f7e2f4fc02570d6b176ebf5afefdfc5ebe8b5cf83841f179f55ef389cee077eb33eb3b379fde7607415f550f57178befbd79303ff6dfbf1dcbb9ac15f6fdadfff72ad3e75def5ba4d5fafe7ca85956ea87b32cdd2eef77a7fc857f7a5fbcb8fbfafcf76f9bb8b62e952e1d7ef5efd215b28fffd69d27d9522fd7ac13975d6facc951dba87fbe59207e6cf3bbed873efcfbf0e231e779f2663ed658dffadc6ff86bcd1e9b17d6a5b6fca1cf7671d7e2bb79fb7781e73f80f5f57a787ef7a91a5ce637ba36bfec9b7bf0e98d991fd7dcb36f75c796b25727ffe5893daf9afcefef67496f6975ff3be86dd6bbd7d77f47f1bbafa1c7b9a79bb7f30cc3ee97df3ddddb8c3e9766b5d4f6a627eecb13ebea7f7ffd5c159f67f8fdef7107f9d5f7a1edd375aa8bcbbcb800b55db87badf8a5bd905cc979bf668ba96d5ff4affb5a6f8776b5f5b17ce3c71d65bfd7ef3f23a55f6dce4f83c86d32bbb : Nat)

theorem tree_15_14_zero : tree_15_14.getBit 0 = true := by decide +kernel
theorem tree_15_14_cov : allCoverOdd tree_15_14 15 6101 3044 0 = true := by decide +kernel

def checks_15 : List (ℕ × Residues) :=
  [(6091, tree_15_00), (6053, tree_15_01), (6067, tree_15_02), (6043, tree_15_03), (6011, tree_15_04), (6073, tree_15_05), (6007, tree_15_06), (6079, tree_15_07), (6037, tree_15_08), (6089, tree_15_09), (6047, tree_15_10), (6029, tree_15_11), (6581, tree_15_12), (6599, tree_15_13), (6101, tree_15_14)]

theorem pass_15_ok : filterTreePassMulti 639807156543895433293744650107114980326642524425208590357 checks_15 5999 2 1 [] = [15, 16] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

set_option maxHeartbeats 1400000 in
private lemma checks_3_ok : ∀ x ∈ checks_3,
    1 < x.1 ∧ x.1 ∣ 22548517238719239140584387372066529690057547337706139825583053029 ∧ allCover x.2 3 x.1 x.1 0 = true := by
  intro x hx
  simp only [checks_3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, allCover_of_odd tree_3_00 3 6047 (by decide) (by decide) tree_3_00_zero tree_3_00_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_3_01 3 6011 (by decide) (by decide) tree_3_01_zero tree_3_01_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_3_02 3 6053 (by decide) (by decide) tree_3_02_zero tree_3_02_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_3_03 3 6091 (by decide) (by decide) tree_3_03_zero tree_3_03_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_3_04 3 6073 (by decide) (by decide) tree_3_04_zero tree_3_04_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_3_05 3 6089 (by decide) (by decide) tree_3_05_zero tree_3_05_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_3_06 3 6043 (by decide) (by decide) tree_3_06_zero tree_3_06_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_3_07 3 6007 (by decide) (by decide) tree_3_07_zero tree_3_07_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_3_08 3 6079 (by decide) (by decide) tree_3_08_zero tree_3_08_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_3_09 3 6037 (by decide) (by decide) tree_3_09_zero tree_3_09_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_3_10 3 6067 (by decide) (by decide) tree_3_10_zero tree_3_10_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_3_11 3 6029 (by decide) (by decide) tree_3_11_zero tree_3_11_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_3_12 3 6173 (by decide) (by decide) tree_3_12_zero tree_3_12_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_3_13 3 6101 (by decide) (by decide) tree_3_13_zero tree_3_13_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_3_14 3 6229 (by decide) (by decide) tree_3_14_zero tree_3_14_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_3_15 3 6421 (by decide) (by decide) tree_3_15_zero tree_3_15_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_3_16 3 6199 (by decide) (by decide) tree_3_16_zero tree_3_16_cov⟩

private lemma solve_k3 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 6000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 3, (B + 1 + i)) : A = 6 ∧ B = 7 := by
  have hmem := filterTreePassMulti_mem 22548517238719239140584387372066529690057547337706139825583053029 (by decide) checks_3 3 checks_3_ok 5999 2 1 [] A B (by decide) (by decide) hA2 (by omega) hEq
  rw [pass_3_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hprod_eq : A.factorial = (B + 1) * (B + 2) * (B + 3) := by simpa [Finset.prod_range_succ, mul_assoc] using hEq
  rcases hmem with rfl | rfl | rfl | rfl
  · have hlt : (3 : ℕ).factorial < (3 + 1) * (3 + 2) * (3 + 3) := by decide
    have hge : (3 + 1) * (3 + 2) * (3 + 3) ≤ (3 : ℕ).factorial := by rw [hprod_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  · have hlt : (4 : ℕ).factorial < (4 + 1) * (4 + 2) * (4 + 3) := by decide
    have hge : (4 + 1) * (4 + 2) * (4 + 3) ≤ (4 : ℕ).factorial := by rw [hprod_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  · have hlt : (5 : ℕ).factorial < (5 + 1) * (5 + 2) * (5 + 3) := by decide
    have hge : (5 + 1) * (5 + 2) * (5 + 3) ≤ (5 : ℕ).factorial := by rw [hprod_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  · refine ⟨rfl, ?_⟩
    have h720 : (B + 1) * (B + 2) * (B + 3) = 720 := hprod_eq.symm.trans (by decide)
    by_contra hB7
    rcases lt_or_gt_of_ne hB7 with hlt | hgt
    · have : (B + 1) * (B + 2) * (B + 3) ≤ 7 * 8 * 9 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      omega
    · have : 9 * 10 * 11 ≤ (B + 1) * (B + 2) * (B + 3) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      omega

set_option maxHeartbeats 1400000 in
private lemma checks_6_ok : ∀ x ∈ checks_6,
    1 < x.1 ∧ x.1 ∣ 1796475708124498360751605374983 ∧ allCover x.2 6 x.1 x.1 0 = true := by
  intro x hx
  simp only [checks_6, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, allCover_of_even tree_6_00 6 6089 (by decide) (by decide) tree_6_00_zero tree_6_00_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_6_01 6 6079 (by decide) (by decide) tree_6_01_zero tree_6_01_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_6_02 6 6029 (by decide) (by decide) tree_6_02_zero tree_6_02_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_6_03 6 6007 (by decide) (by decide) tree_6_03_zero tree_6_03_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_6_04 6 6047 (by decide) (by decide) tree_6_04_zero tree_6_04_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_6_05 6 6011 (by decide) (by decide) tree_6_05_zero tree_6_05_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_6_06 6 6101 (by decide) (by decide) tree_6_06_zero tree_6_06_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_6_07 6 6043 (by decide) (by decide) tree_6_07_zero tree_6_07_cov⟩

private lemma solve_k6 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 6000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 6, (B + 1 + i)) : False := by
  have hmem := filterTreePassMulti_mem 1796475708124498360751605374983 (by decide) checks_6 6 checks_6_ok 5999 2 1 [] A B (by decide) (by decide) hA2 (by omega) hEq
  rw [pass_6_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 6, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 6, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

set_option maxHeartbeats 1400000 in
private lemma checks_9_ok : ∀ x ∈ checks_9,
    1 < x.1 ∧ x.1 ∣ 3485768371820095390302667641526666929379068359490819605918899 ∧ allCover x.2 9 x.1 x.1 0 = true := by
  intro x hx
  simp only [checks_9, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, allCover_of_odd tree_9_00 9 6029 (by decide) (by decide) tree_9_00_zero tree_9_00_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_9_01 9 6011 (by decide) (by decide) tree_9_01_zero tree_9_01_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_9_02 9 6089 (by decide) (by decide) tree_9_02_zero tree_9_02_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_9_03 9 6067 (by decide) (by decide) tree_9_03_zero tree_9_03_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_9_04 9 6079 (by decide) (by decide) tree_9_04_zero tree_9_04_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_9_05 9 6043 (by decide) (by decide) tree_9_05_zero tree_9_05_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_9_06 9 6091 (by decide) (by decide) tree_9_06_zero tree_9_06_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_9_07 9 6053 (by decide) (by decide) tree_9_07_zero tree_9_07_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_9_08 9 6047 (by decide) (by decide) tree_9_08_zero tree_9_08_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_9_09 9 6073 (by decide) (by decide) tree_9_09_zero tree_9_09_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_9_10 9 6007 (by decide) (by decide) tree_9_10_zero tree_9_10_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_9_11 9 6037 (by decide) (by decide) tree_9_11_zero tree_9_11_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_9_12 9 6221 (by decide) (by decide) tree_9_12_zero tree_9_12_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_9_13 9 6151 (by decide) (by decide) tree_9_13_zero tree_9_13_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_9_14 9 6163 (by decide) (by decide) tree_9_14_zero tree_9_14_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_9_15 9 6121 (by decide) (by decide) tree_9_15_zero tree_9_15_cov⟩

private lemma solve_k9 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 6000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 9, (B + 1 + i)) : False := by
  have hmem := filterTreePassMulti_mem 3485768371820095390302667641526666929379068359490819605918899 (by decide) checks_9 9 checks_9_ok 5999 2 1 [] A B (by decide) (by decide) hA2 (by omega) hEq
  rw [pass_9_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 9, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 9, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

set_option maxHeartbeats 1400000 in
private lemma checks_12_ok : ∀ x ∈ checks_12,
    1 < x.1 ∧ x.1 ∣ 1847695076089782340466598479471 ∧ allCover x.2 12 x.1 x.1 0 = true := by
  intro x hx
  simp only [checks_12, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, allCover_of_even tree_12_00 12 6007 (by decide) (by decide) tree_12_00_zero tree_12_00_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_12_01 12 6073 (by decide) (by decide) tree_12_01_zero tree_12_01_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_12_02 12 6029 (by decide) (by decide) tree_12_02_zero tree_12_02_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_12_03 12 6067 (by decide) (by decide) tree_12_03_zero tree_12_03_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_12_04 12 6089 (by decide) (by decide) tree_12_04_zero tree_12_04_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_12_05 12 6053 (by decide) (by decide) tree_12_05_zero tree_12_05_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_12_06 12 6217 (by decide) (by decide) tree_12_06_zero tree_12_06_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_12_07 12 6043 (by decide) (by decide) tree_12_07_zero tree_12_07_cov⟩

private lemma solve_k12 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 6000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 12, (B + 1 + i)) : False := by
  have hmem := filterTreePassMulti_mem 1847695076089782340466598479471 (by decide) checks_12 12 checks_12_ok 5999 2 1 [] A B (by decide) (by decide) hA2 (by omega) hEq
  rw [pass_12_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 12, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 12, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

set_option maxHeartbeats 1400000 in
private lemma checks_15_ok : ∀ x ∈ checks_15,
    1 < x.1 ∧ x.1 ∣ 639807156543895433293744650107114980326642524425208590357 ∧ allCover x.2 15 x.1 x.1 0 = true := by
  intro x hx
  simp only [checks_15, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, allCover_of_odd tree_15_00 15 6091 (by decide) (by decide) tree_15_00_zero tree_15_00_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_15_01 15 6053 (by decide) (by decide) tree_15_01_zero tree_15_01_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_15_02 15 6067 (by decide) (by decide) tree_15_02_zero tree_15_02_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_15_03 15 6043 (by decide) (by decide) tree_15_03_zero tree_15_03_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_15_04 15 6011 (by decide) (by decide) tree_15_04_zero tree_15_04_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_15_05 15 6073 (by decide) (by decide) tree_15_05_zero tree_15_05_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_15_06 15 6007 (by decide) (by decide) tree_15_06_zero tree_15_06_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_15_07 15 6079 (by decide) (by decide) tree_15_07_zero tree_15_07_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_15_08 15 6037 (by decide) (by decide) tree_15_08_zero tree_15_08_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_15_09 15 6089 (by decide) (by decide) tree_15_09_zero tree_15_09_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_15_10 15 6047 (by decide) (by decide) tree_15_10_zero tree_15_10_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_15_11 15 6029 (by decide) (by decide) tree_15_11_zero tree_15_11_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_15_12 15 6581 (by decide) (by decide) tree_15_12_zero tree_15_12_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_15_13 15 6599 (by decide) (by decide) tree_15_13_zero tree_15_13_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_15_14 15 6101 (by decide) (by decide) tree_15_14_zero tree_15_14_cov⟩

private lemma solve_k15 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 6000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 15, (B + 1 + i)) : False := by
  have hmem := filterTreePassMulti_mem 639807156543895433293744650107114980326642524425208590357 (by decide) checks_15 15 checks_15_ok 5999 2 1 [] A B (by decide) (by decide) hA2 (by omega) hEq
  rw [pass_15_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 15, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 15, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

lemma suranyi_mod0_le_6000 {A B k : ℕ} (hk : k ∈ [3, 6, 9, 12, 15])
    (hA2 : 2 ≤ A) (hA_le : A ≤ 6000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i)) : A = 6 ∧ B = 7 ∧ k = 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(solve_k3 hA2 hA_le hAB hEq).1, (solve_k3 hA2 hA_le hAB hEq).2, rfl⟩
  · exact False.elim (solve_k6 hA2 hA_le hAB hEq)
  · exact False.elim (solve_k9 hA2 hA_le hAB hEq)
  · exact False.elim (solve_k12 hA2 hA_le hAB hEq)
  · exact False.elim (solve_k15 hA2 hA_le hAB hEq)

end SuranyiSieve

namespace SuranyiSieve

def tree_7_00 : Residues := (0x746faffeeec7d99f06f28b4f52d59aed737afff9cff8fdc5bf1bccfe3e22777dccca34df3eefe56d976f9fddddfb8c3ec813ae9cebf427c0172c8af37fde5f5bf3d87e5f3b853ed946e67b7ef3e15b1b79d1fbf97afcbca0e65ecba77f56d597f7bb8db9ecbf75a0aa2073f3df713dbef5fbfeacd994be3d9dd273f4abfab001c57dcf87e48e0b737f3a1cc9ca6dd6fa6eeec2defdd997ef1bfd7e22dcfe14d636fdb1f1866459b2f4dffdbeabbe2886e9ef3eb59ef1dbf6872a7fac1ff4cffa9ef5f13ff9ccffbbaf53fde7ad62bddfef73eadd290bf03cc98ebbd24c7b395fab55fe7d7b2c49cfffffdeff959d6facfddfffbceb97e9c354f79bffbb29a9adcb5af33d8419facdf0be336b54ff5b4eff3efecbe246edcbad527efa5a5f2bfba3a5159f7e5eefd8fe17ebbfc6dae6bf73a7aee1a1dfde43faff2107e77ea1c3399bafe6f86adf4d348be6bd3cf68d5f9dfebbf2b7d5fe0763dd8f78dfbf9f79634bf7fa63cb8655f0f769ebb8bff39d3efbfdd729fd662e9e97758ac3f8ee6f8dcf56567fd62ff73b3e71b4ef17797b8d2b19fb78e693b77ae72faff9f39f0923352a929f83eeeededffadeefa472bf0fb92ff5def7dbde570ebddaae1424efff4fde1a7d7d9b34acefffebbfdbf5edb6bf6bbca7bac4d7d95dbbbd6d7f50a9fc29949f9e0f9dfc52c47dde5fd5fd90f152516f355b87fdc30d077eb9ffdeffedc5b4579ffff59f77a31dc5d3173f97e8796ddc9c09eaa9ab767a7dd8dfc7850fb1bfdd37ef83edb6fe146f0513959bf6fd7bb8eb9a5464ed9df5de7b7f31c24d3719cdfb90c66f4ff87aabfbd93a179f11d5db0d9879ffddae6ea58d20971e5a74293aafa7fb9c819376ff7d3dc70c5d9659f33dfbccf9a69ba30e3bcbeff6ec98139dfe5f55c942e5a78e904b1a57675bbff9e19b0dbab88f9e85c9bdfd55e1ff2f66309dfb398ecb2438cfede7bafb9b7262a59d71ddebf6fd9a9c8a0f6287f6db7c1f7ecbbfd8df0a1e3fb1bbe5e6ed5955790393bb69e17e9fce8cba3b8c5eef9affff9ea2da3b7ff7bff9d7ee0b0c3bfe1daacf68a4a8f09bfabfa7bbe234a3fb9f079f929943f950afeb6bdddba9beb235de53dd6fd6db7afdbfdd7fff7352cd9bebe587bf2fff72428755bbd70ea7bdbef7baff49df0fd4e25f77b5ffb7b7777c1f94954acc490f9cf9ff5f4e75eedc9671edf98d4b1de9ee8f72d8e7cdceff46bfe6a6af3b1f6771fc351aee9797466bf94ebbfdf7cb9cffd1dd796ef0faa61d3c65fefd2c69ef9fdfb1ef1bbc6e07fabed4fdd7fb9fab16f3cbd67d12cb2fb561f67f5d99cc3857ee7e084ff5fc27bfb858775e5cefd675b63fdd7e87f1bf77a7ef9a8a5c5dfd4fa5a5f7e4ab5d3b76247d37f7cff72daff2ad6cc7d0fb35f9821bccf5ad3b59594ddffd9ef2ac397e9d73dfffbbf35f6b9a9ff7bfffff39234debe7faad5fa9cde324bdd71933c0fd094bb57cef7fbbd46b5e7bfcaf5ddff339ffc8faf795ff32ff835fe54e16fdb8f79ad7cf79761147dd57dbffb2f4d9a26618f8dbf6c6b287f3b447ebfd8f7e99bbf7b4377765f6bb65393385cfeced07127e1f3bea3800d5fd52fce4bb9bc7d299b357fdfaf7dbc8efbcfce045505aefd379db1ddefe9ab6afee5d37a67053d3f5e9fdf8b9ed8da87cf7ede67629b7ca1dcfa7e1bcfdafa7bfecf5134e803e42fd73975c8137c31dfbbbbf9f6e9b6a7f77cfb2c5333beee447c7f33d8fda3bf1ff39fff5eceb759ab4af2d14f60f99be3777ff5f62f : Nat)

theorem tree_7_00_zero : tree_7_00.getBit 0 = true := by decide +kernel
theorem tree_7_00_cov : allCoverOdd tree_7_00 7 10067 5031 0 = true := by decide +kernel

def tree_7_01 : Residues := (0x12e266cf99b9e7a71ab3eddf4fb97fd7f3e3344fb77ba7be27c99fb3ec4a9fc11965da8a3cbe17a154f74ed678fdcfe3c42cefb772aef654f78fd2ee1e579ff5e84e2e9e75ec9a3b2eefbec37b8d76cdcde74bf7b74ef9ef7bbc795df73bfd3fc93babef22b4fadfbf3f9b3ab9d1ffc379ee5c6cb4778d9c87bb39bac1fe25edbe6bfa6fddefd44f3a927446b960f27b74dcfdd13bdf6b4a3308d8e2ffb9d465e1cfbbfe214e7da5f7f43b34fb95f0f7fbb7ff3366ff6ee94dbb3ff471b6e999bc3d2b1750f77492e5befbecfedf351ad9fbaaedfee0fcde5d71d9ad4edbfdf6f6ef6e1f2bdf4d3f5bfbe1b8afed5fe4d87d6a9f7ffc3d3513ceb4373afffc0f69237c997dba82d8b7afefef1e02fb87b49bffd2b4422f7f1b63be56dedfff740f73be2e8c7d9f7fd6ddd3ebf6f931fff1f3b773e36b52cf0a7d153f169c7ea1b6195c4cf58de34e64ddf2ffd53c7efe95d5a65eea695f0a7fdf6d906faf4cfd6bbbee8c462f77bc777bfdbbffff1367d7c75aba6b5de9fb3eabdaffdfb638258585b6fefb1b974f73be6dfcfaafb5efdcd59f53f4b8cf5f7cdde8bffcae3ef5de7d7efef102d222767c3fe55f6fbb3f4c4db7374f197fefd8f6a3ba2c2f1bf2797bc7c5af11ab31eb479170b5f21ae56bed6fcafcbbce6cf771b8ffd7e15f27daf51449ddff2b3f2ec59fd7f7bada7cd11e7b79345666117fea27d577b56dbf60dfecfc3fcfdd165e5fb7f3d7f6764f696bbacbd679dfa53e64ba5369b6daf2fcfd952697d4adbd7c1ef7bbaea6bd17b7bf0ba6e59df18dbc6dddff6c43f9dfe6836e9334603addda7dc6efd4eb1797edb21ed603fc5f93d1ade251fffc2ff50f571494fb3bfdd60cbc7cc2ff9ff5c1f36c742313ff7fffbff2310b8db3e0ebfe7fd0cf8f4c1aeff737ca4a3abc2bfd0fffe291ed62f27e8ff01ade136dfa7a35cafdd8ef96eed7018b325db059fee7f08dbfeeed8f6c63ee69d9743f7b7a2f595d777bde0faf6d4afa592a6fcfd3d6db65b297499f297ee79af4d775a5bc9b9bfaf3fb7e9e9a2efcff0fcdfec1bf6dab7baaf915ffa2199a8b27b79e22cf96d77bfafe68dd3f353feee48a2bd6f93ea1faffc763bbcd9cf74fd4fdadf5a9d613eb43a278b5e335623d68f8f7a793f63d0d17715bc6fdffa63cbb3b6c8cbf377dbea9ff0f9b9112d023dfdfaf9eebdf1d4fff45eecfbebcc74bf2be6acefdeb7d57cfed9f73bcba7637dfdb686869071b7effd6f55f37e5eeb59756b8faf9b23ffff76ff7bb8f7bbd188c5df775afccbd7d826dbeff943ea595de996aea5fdf8f2affd3eec99cb1ec6bcc8ea61b615f8e5a3f2a2f943cd2b5b1f3bb73e3ffe327dbf5f2eedaffbe6f8c5d1f73bc0bbffededa9f71b63fbd108b52fff64b7877d01e3dfdfd7b46d0576fa64fb125bc0fffd73b0b5cf22b2f0fffbe55af86c9feadfd4761f7f6bf2cbef53e1dbddbdbeff6dcad66e3ae9ecfc1dfedd577e6d62b3edfcdf7df69d24bbbc2ba352f0f6665db638bff376ca5ddbfd9b33ffb77fbc3ea77cb370bfbe96f9ca11ff77ce1e98ae77fd1c6c43314b5bef722efcecbb793c1a7588b92573c8afdeefd97f59f6de91fe0d76737784e6c7b8b4d8e9de7b0ffe2e757367f3f7ed7cb513df57724ff2ff73beea78f77bde7dcbb7bf4b9ececdbac77b0df7ddd37164deb9e5d1c85ebfe7a9e1dd2fc7bca9bdd53bb7dcd08f1fcefc79adcbbcaa17a1f4f1456e9a620fe548df37e64f91f7977bb7c8b31f3faffa77cbeedf3563979e7667cd991d3 : Nat)

theorem tree_7_01_zero : tree_7_01.getBit 0 = true := by decide +kernel
theorem tree_7_01_cov : allCoverOdd tree_7_01 7 10093 5044 0 = true := by decide +kernel

def tree_7_02 : Residues := (0x17fbb31cf8b752be69ebbdb93f9f5a7352216d6f36eef6ef668d7e59ffd86faf8b8937b9b8a93771f47eea4feb4d07ceb2916c3c1cd1ea6957bffe7e77a646cfccfdebf9b6bfd7f81f627e2853d3ffae59f6df9f74cbfff8effa2ef2f167f2d76bfcb4ff237aedfd177c57d17e7dd07feeaf7fddd6d2fff2e7fd337422b9fd8d4aa7ff775f7bfb2dffe85fcbedf6dfecc880d4cff75fffcfe34d61f705fb8aa8c4ce2d83df6b3df7d4cc2fb5aea7bee4d8cdfda297d79336ddce55dae5ff09890f575fb1fffeeee59e761efec7ffb9f5e07b945876e5e897d1edb7f3bb519fd9b9158a8ecc71b6bc2c97ab3ff3fc3ffdb3c39f6755fb791d6faf2eb461f87e4ccf97c91dfb7bc56cf63936ecafe9af67f3bdfaf7d14e28e6737c7757fcb7b6df677ca3c156cb6ad1f87187f8d9ffabdf7f217d16a1cca0b554cfefebab9e5ff7b82effab8eb98a7ef3ac45edda35e8ffd2bb7cc8ce7cf7ee6ef573fd77c9faf9085f8c5369b77b7f47ed2b45ffd5f16fbe33f633c6e9321fddbafb7fe0c716aba97f0befcf7cf4b0c0db9f28bd6dfeefdb6bfff3fd4b7c93e5d5fdfa571c618496cbdfa6bb0ebb274e6fe0fefd96a6df7d2fd9f1f926a6fcfdffcb797ef5ff4cff7d7fe7f75bfa7ae42e3eecf659eb576c35eb5adb7dbbddfe3def8ffcee9fd3bbc7296bdb8a757f6be4998ddad173c70b1fc7dc33fa07df3f75ff18ffacf435552fe7973e27653dded73bf492d8dd1f49e87e6bdbabc45a37a7fedfebfdb6ff06547f0f93d79ece6bfe0b6a8361e8dedff7908e8f59bd67754e9f36866a1b7ffdcc78a3fe99aa9efd567accccb51fff77f348dff16171fa5df5d7f76adc9d3d58efb30a279fe6aa9f5ea394f7bfd47e97ba747f8b977a5f8aff7bca715ebe5559fe7914337dc6af2e4ed5bbfaebee97e3a1a3fec4b3fbbffe2b4cccd79aafde55665ff1478cefffb615985b3e5cabb9af66bc5c427bfedec5e1b055b41ff59cde7af27c3f8a983fdb6ff5fedff97b1688f576f59f85e4be2ec6d24bf73adeef29b91f3a79fd2aab0bcd7fc63febbf3ef817f30ef8fe3438f3a2d6ec6649f5bfab9476f5a538f772fe5dcffc7def1feef76fb6d6b5eb0dbab5e69bcddf1d09d797f6bbf9ffafbfccbfebdfa7b4ffefcfd95927e3e6fd2fbed95a6fdfc1fd9cb9375c37597ef4da48618e3a97efeae9f24fb4aff3fff5b6fddfedaf453e76c0c34bcfbcfdf43fa5755a38c1ffb7d76efe1325d8f31bf31f7da3eaffe8b52df8bfb7bb65b28c7e8427d7e4fbaff3abdd9dfbcf9cc4cfb752ffc5eb16ede88d73df94675c757fdd077bfe9e7575fdfccaab414ce15a2fa13fbef57fe6c7f86387e2d5b4daa0f14fb9bedb7b4ffabb8fb399c51ca2fbd7ef73f9bd65fd4ddb271bcda8f7b7ee24fa7ccc9f87e18b5d3d7dae27b7eab9be70f36fff0ff3ff357a4d0f5b638cdc546a2766fe62b773fb6de2fa45e9db868a7781ebe77ff8dfde1b9e69dddfffe37ebabc24643fe9d6ea9ceedb327afa516fecc6c9df795d6b7d0ccafbef35bef06d1cc8c55477e83be1acb1fcfffebbfccac044cdfedbedf4fe85ffed37f7bebbbff954ac6fe7510bb32ff9d3ffd2daeeffbd5dff82ef9fa2fa8fba2fedd7b13fcb4ff5bad3f9a3d3dd17fdc7fff4cbbe7edbe69d7ff2f2851f91be07faff5b67f5efccfcd8997b9f9fff7aa595e2ce0f0da2535cf82cb5fc95df8be3bb2547677b24747d7d86ffe69fac59bddbdddb3dada112b396be7f276f75e59f52bb47ce3377fb : Nat)

theorem tree_7_02_zero : tree_7_02.getBit 0 = true := by decide +kernel
theorem tree_7_02_cov : allCoverOdd tree_7_02 7 10037 5016 0 = true := by decide +kernel

def tree_7_03 : Residues := (0x59ffcdde84fac5f96ce82997346f75d65c6ffb23428375fcce913edb6dce75feb7bfcfbddc4d5fe188b72635fbbff72359df899bb6e9b3bf843d95b6758fa912adff7b67eeff273fb5daa34a9319f990ceef7fa96ff2ec7fc46fff7bfda6e3feff670037eb79193e6ced9f3da3bf1e5fff770f3e4c8fbf367fe937f4d56ff18dfebcdfff696ddeef7ede8e4f3f6f75c28da1d4ccfe177da137abede63bdea53479ed79f57316fcb7f03afa3fee6b9b86ddff7a7753c7aff7ea1e3eb49c6ecfeff7dfc41df647eda54ffb1c7ffd316321f3b896ab37ccece3f78ece329dd82f5eb49be3977d8fdfd7f7d709f7fb735951ff4ff57b3d187ce1b9cded4db5dfdebe2bfef4ff0bf3d762ff847d37a7b959dd87e4bc2bb0f657ad3b775e530f4287e58377684e1a24f3599eff7e8c6c7fed7e7de9fc8a8967ee503db6bd89d7353fb1d174b2ec65573a34b565a67a6d7ae1dce717b1ab4af38b7f806c207e6abaed767bcb1df5cba4c7ddaff72d159faf42c24b663bfe0c1b1be578c7161eb7dd615aa4be5a9f31fff6effcef7ff1c1e26fd9b23b45d9ee3c3ba0bff74744df29f96aebfe7e3adf6f7ffea77b8adfe6adfde51f1bfa3f77fabb6b77eb63bfb36f9759bc6fcd2e755d3dc33fedce7e954feb76d7cfe9fbcd3f5ebe48dbd57fdd01eb46f3d82f3f7ff4b54b3fdaf6e3af54c43f5ce476fc7eaf9e6b8f45f9e37246ffd8195fe3a7f9b7a049dbfff8e797cbee677bd85ed1e55fdf3248efd21db1b6a39eff37acadd77a9befb70fcbbf4fbfbc1bfebd34ba4d5cb2ea5ab7c0fd7fb7eebe94fc85fee9ac0b35fdfe9b32fdcfab5fe2f1f92deffeb73a3f6e717531515e54bd1f6b6e1775d4d5fcd1fcdf4789bf4d7ebdf91f7ffbf9fdffef89fbd7eb2fd91e2fb3f8b3fab2baee876d6f8bd2a7a8a8cae8e76fc5ced7ff7b49f8f47fad5f3bf4cd97fbfacd035977fa13f297d77edfebf03ed5a574d3ab25d2cbd7fd83dfdf2fdd3f0edf7d95eebb535ecff79c56d8db84bf7124cfbfaa78b7a1bdee677d3e9e71fffdb9205ed9fe5c7fa981bff624ec79fa2f1d679f57e3f6e273afc232af5c76f5bfcd2ad2ffefcf41bcf62d780bbfeabdb127d7afcb3df97f3eb6ed7f2a97e73b7fcc3bcbaae74b3f63d9ae9f6cdfdc6d7eed6dd5feefc5fd8f8a7bfb567fb51dee57ffef6fb5c7e7fd7569f94fb22e2effd05dc3c779ba2dc4d9bf647838ffef73ff76fff8cf95a7d255a86bbed7868e31ea7d8d8307fdc66d24342f5f9a8b4eff5bbe325d3afb8d3de6eb75d567e043601fed1cf52d58de8e73b875eb65e65a6ad2c5ceaa6374d2e8b8dfcaceb91bd6dbc0a77e691513f97be7eb7fe36317eff799acf24587216eec1a7e142f0ca7aeedcb5ea6f0dd43d27e1bb9a9de5ecbe21ff46ebcfd0ff2f7fd47d7bfbadb2b7b39d873e18bcdeaff2ff8a9acedfef90ebefebfbf1bee9c7d92d7af41bb94c7371efc73733ecd5691dcf84c68cbffe38dff2a5b7e26fb823fbeff7f376392d7c7857eff5e3caee5effbb61d9d677fc5f5c0fed3f68ceaf9eb79e2ca57bdc67b7d5ec85bee87f332b85b143aef6fcf2717b7ef77bb696fffb3d7fb18ff6ab2fec97fe6cfdf1327cf0eefffa78fdc5bcf9b7367c989ed7ec00e6ff7fc765bfdefff623fe374ff695fef773099f98c952c55badfce4ff77e6deffb54895f1ae6da9bc21fdcd976dd991fb9ac4effddfac64ed1187fab23bbdf3fded7fae73b6db7c89733faec142c4dff63a6baef62ce99417369fa35f217bb3ff9b : Nat)

theorem tree_7_03_zero : tree_7_03.getBit 0 = true := by decide +kernel
theorem tree_7_03_cov : allCoverOdd tree_7_03 7 10091 5043 0 = true := by decide +kernel

def tree_7_04 : Residues := (0x68f9c937de27e5d67bcbd1e69e1f4fb0ecb4939ef1ffb976ee8bbb6d7daef2d7bad5e54f58cd79b5fd0ffbdb17f51b5cb758f5faa2eaeff6747cb37d5997829fffab9b631a7fe7f8158acb4c559b3afd6fd5b7e687beffabb636f0bbd7a839eaef9557afef4aff39c6b29f5babb2a77bd163fbfb0779055b4f25ff79bf5dbde2ffc65a65be437b9ef21f7d5fa7dfbefe6f5ff6dd7fd0a96786d7368b6ef8b59c9e529fed7fddf5f79733be7ee4fcf01a6cf5b7f72c7f1fd6ff986efadf1ab147ef3fbb7bc17dc0ac95f7ed5eed5f1c1d467f2f7dcaf9e4b5479d9d2bfbe3fe7e5f76fda7bfbe7a62e6db99f1ef75164ffba8d77a3f32ced4bffb1df5f5852ea6efff743311f2cc5a7a0e97f7d4947b1dab7578136797af0f2ffe5a3ccf856cb34fc71dae9b45fbe6dfaa454b9f7f6f9c6f97784df5775e8676771e92cc426ce2afce5fdbf6d0e76bb577fb1ff57f79f1d6f191effe3ffb35b6f76dfb7ec06f3fbb3b9f9eadf49cf7a2d6a57b7a7a7f047fcfaebf885d3ec5bd47bfafcecbcef8ebd95c2fbdddf7fc4b243a587ccf06bbcf1d825f676bffcf7353f5b387a77cf8785eef7f94bd36753ce56ff4d47c4feb3cbf6f70a7eb9fced3a223b1f7b6b1d11c3dc9f43e97695ec79787abc47d5f55ba79eeb6fbaf79fcfb1e5f5dbf60fff77bcea7ef0d35de1754e7bd7fffddf6b8c39eeaedd4efcba5a558e6d13fd4d747f37d3f9bffea37d387aa65e71f7237f9b95cf9b3ff0e37ef1cdd2dc7fd3a646c6e97e7f9bb9b1fcbeffbadbadf57f49fbaaf1fe3f537709b8efa8fb5f54d57bf3ca43fb86e7dc21b4c23d9ef9fbf66f26a7cfff0f77d62cfa43d8b7a367ff8f8a9d1cdff34d7fc7545becef595ff3abea6ff657d5cffa9af737da2ae3feb2cffb38b951f1ffe6c5ed1bc25f346beef0fff3e564f66fdf9f79bc432d843be761dfc253cfdeab2afadf15f71d90eecafc7f8f55df92feafb5db5dff7d3f8d9dd9fe7e97636265cbfe3b4bb38f7ec70ffcd9f3a9d9fec4ef8e7a655e1cbec57ffd9fcbecfe2eb2bfc8b671aa5a5d3f72bb75779c31d6fbbfffebde72ae87bacb0f7e573deefff06fdbafa78df3f9ef5df6d779e5daafabe23d5e1e9e37a96e97c2f93bc388b8d6def8dc445cb73f9d7e50ef6fd3cd7f23e2b2ff6a73cae6cbd29fef77a1e1f3ee5e1cdafcacef3ffd6e6fa41b8f3dd60f33e1a5c24d23fefbbbdf43a9bd71f73d373f5fde2bda37cba11fd75f3fe20fe5e5edea56b45ef392fb579f9dcddfcf6037edfb6ef6dacdffc7ff7898f6b8f9efeaff8dfeeadd6e70b6fdbfa73f5473642334978ee6e617aeeafb21ee9f639f6fef9d2a255fb67dfa2d975b8e3f2cd36a1f33c5a7ff4f0f5e9e6c81eaed5b8de292befe9705e5a334f88cc2efff76574a1afafb8dffd2b734cfc5eeb15dff268aef78f99db67465e7dfde5bf6efa7e7fc7dfd4b9b9e2ad279f53bef4fe62b838fab77ab7efa93503be83deddfcf7e28d58fb5f7619ff6bf8fe34efedaf36580f3f277e7dcce9efafbbfeb7f94a7939ad1f76d16ceb61e6950bfebb6ffaf67f7dfbe5fabef84f79dec27da65a63ff47bdbafd9effa4f2daa09ee0dfdfc68bdee54dd5daf94d639cff52f7f5eaa9f7579c15ebdd0f6c6dd5ff7de167edabf6bf5cd9aa32d351a81fe7fe58c6d9d5fff941e99abecd3e2e6ff757455faf1aed3ad8afe8dbdff0bfad9eb31af2a7ab5deb4f75beb6ddd1776e9dff8f79c92d370df2f879678bd3de6ba7e47bec939f17 : Nat)

theorem tree_7_04_zero : tree_7_04.getBit 0 = true := by decide +kernel
theorem tree_7_04_cov : allCoverOdd tree_7_04 7 10007 5001 0 = true := by decide +kernel

def tree_7_05 : Residues := (0x1979eefd177e3709e5f8dcef09bddfe6bf84737558ea8a1aa9cfbceab6bf6facb66979bb6ffeb9d6ffee5f7bb3bcf9ab2f74f0caf7dff5f4de9fb2f12d939880fbe7effcff89de7c1c1fdf2e16d6f1c78e1dde7b5ffed25b8745f8f5ba768137f215b47c9aefbffef7cbe78e772c5e7edcf73ebf7009efcb433fdbdf5c8ee790e1729e563c56aee3fbf16e519b7ee044ba9ff027a3c7cf186fdf3f8cc5bfdf737d4f75cd672179fad1559497ff85fb37f6b7768fff597af7c8f74e6edffa69ffbf47ff3a54764fb96cbdb2f73fa2b25ebb37fb60f32cbedcf7e9ffc51886fbccf973495fb7fbbebb96c97af157c31df79155b7ee7791785dd563333179bf764793254dc95d779bb577bf7607f4ffdd9db50bca6faebbf5f8befec7d7777eff693f64bdd534d6d186dd7fb3d5a6adafff36ffbe58ffff70ba2ceaefe6cf56335ae9cbaed4bfaabcf3fd2471e673df34a6fe7b7a8e7ffdc7e98fbfcfe7dcd35cfe576fb8deff7e59efd6ab50a67f2bc765d1d625d37d936f93c9fc657b057d1370faa25be9dfc7bc9bbfbb4b4237fce4ae75eb7bef7b3fb72ebf07d67bf24b7caf977bd9b9eace3c0f59c5c5db8bfdeebedeef98a94c7cfffffd5173edeeffbefb969f3b26e1b3b3e5efe273b8c8782d765d66fa85cfff07963e97be3d9fa7d89cfdfdb79dbf93dbb9772aeeda7bfadbbcbe8d6e5737f4eeb7ae79355defbc7fedfd1d0f1fb8f95ffb9d3ede190af18b4f75ff135b7c6efb87df3eff6f35aeffbb7e7e64eefbee31aad8fcd2ea76fd15ff573fff9f35cc3b7f7bd22c61e8fb5eb1e934e7f3ff49a9dc72fd5c5ae3ddb97254699987d51ffc7adf8d6734ed10efe5eb337ba639d6fcff42dbe57f6b1bcdfadbf3ddabdf3f3ef56ef3f6d7ecf635bfa9f6d0bfcfdae71977b335e9fdc22dcb39ac7ed78ffe2af866658a93a76ef1d68eafd38ee564bff3f9cb25e35eb7c5e18d12f7bfb70ceb3e7fff3abfea2fdb95d2cfc6d5631df7ddc99f9fb77fdd6b3dbfdf3ef877dd8fb6b23febbcb463d4261edf2e77fea7c77e3c2e2fedff8f7deeab279d7b5dcbfb3a9dac5f4f76d7f796ddd53ba776f27f6e7b6fefce46f97e6f1f7a5f1a783ffce857d9ae9bad0784c77391fde9f37361d9373e5a77df7fddedf3a2afffffcf8ca5467ddedf5deff476e8e8e6bc0f1cd5e766f7ba7d4fb493f79af83f5d3b7f37bdf7b5eb9d49cffb10b4b77f764f78fee5f69157c3b22fa837a98fe4f27db26fb2e91ae2e9b8f53f9942b55afde69fbfdec77dba9fceb2cef9fcff7c65f8efff9c57b79fd94b3ef399e3892ff3cf557f4add74e5d6b31abcd9fdd5cd1743bfffc69f7fdb3ffd6d596af37faed862dacb2aef49bf25bfdfbbbaf8dfdf47ebf75d7d94f42b6e6effcbf81bbf7bab767baea4eca932789bbf67a33331aaee87a27b9dfb6aa27bee30faa3d7a4da775f77fb7ea4b3a7ccf7d84628ffe5fbcedf4d33c1b7fb375e93517f3bd36f4da77c9b8a973ff8bf7fe597fedd9cbbc4fbd7a6bffc5bbb5bfb37e87ffa4a6aa2d7e7a139acebbcafb3beff68cc7f3efd863cf8f17903fe574881dfb6629da3f7f1dd5a8f1a9e53a1c279dc4ebef6ff30b4fde403bf5f3bcedf9e8d3b9c79f4fbdfff7dd64f8b6a13fb205b976bc7e8b87692dffeb79eee1c78e3dada1d3efe0e0f9ee47fcffdf9f7c046726d23d37e5ecbebfefbd4c3cbbd3567cf7377be9dffdae75ffdb767a59b4d7dbf5b55cf7ce5561455c6abb3887f59feef643dcec7e9e43b1fba2fdde7a7 : Nat)

theorem tree_7_05_zero : tree_7_05.getBit 0 = true := by decide +kernel
theorem tree_7_05_cov : allCoverOdd tree_7_05 7 10069 5032 0 = true := by decide +kernel

def tree_7_06 : Residues := (0x1fc8f76f7a5afad45ad8ceff97d2f04e0357de65dbfefb81b97b52d23df56f2fd7fab1efef4ed7ad656ecbbdcb4f56eacc9bfd5fadfe7e57d43b97fbb0d3f2df0effe66dadf3cec7179ffac92a6ca9aa2befd5ebfa67edfe4f7de9f7b8e0df7a9fa6eeb1bfe1b4befad6585ef2cee0c435e4eedb35f66d55dd46fca76ef7a3277b06fe7c6b4d3d7fef78e1d760e9f37f5e39e7be7bcf36f9dcc36fffe8d893fbb97bd732d1c3cda5cfe97ee9c57f37219dbf4d694c7347fa47c40fe2faf96a3da8c486ee9ed56ca948ed9ef1c3167acc3757f9e75e5deb2269d7299e4366fb639522afdfd4489f6eb3def63879befefc7f7e4b0deb7ebfd7fdcffee4f53f7b9fd8fbee1a102fd6feeefbd6f3f6dde38df6e9edf57fe23f9ce699fc3e1cf937ebeef2ecb787b437d82e8fddd78b93daba65c306dfd249f67b1b2e9dc5ddecdc1bff67fffffffabfe9dd86ed6191a5d5b1bf35ed1ffbcbfd621edf2ffb7beefaffd612e3eed87e8e93be9594739b267bf2ea8e7e9fd1e9f7fef8fd7296fcf7f6c58a2f8fbdcf956ff3c7f9f7607f12050f55cb758be7fff9eccf4daddc3e09f6d752dd5e3fe8f4d9eb76f9f8cf5aeebfc67f76adb7663abfebeee5f78773acb5f6af96f75f2f9f6664bbd7fbf7d5e1e37ee5ffc76d2beedee9afd19d32bee3bdf763ecf83e2b33b6f0756fcf97fb6efc6a7f3cf3d3fff56eefc544c6ddafe202f7a93f7371bfb77a0b2a9cc5ff934d1d8fede26fb36a39f8f552b51dfdf1e77216f8afe4a67b57ffa75f57b7d31819a3d14ada9373cb068ab70eaf5cf7f662d557e8cf9c955effc79debebffe5c07afe617ee3bb29ef96ddb1ddcf5f61df76dfbec614f74ec49b6eea7bd177a7f6bb8c56ad8006d5a8c775bf97ba2f795ddb648dcbbca18df7edbbee1bebceee36eda7de53771dfa19fd780e9fff5f5ee78ffdeaa4e7cc5faaad19bfbcebd5c3b545834f3b256d4a2f1660632fb7abeb97ffab79949fd47da13b9e3efee2b52abc7e715b37d91edfc6e2cb27fe8ce553417bb7f63b3bf257bd011fd6ed8c8a8fdddabfff2f3cf3f958fddb7fa7cfdab83db73351f07cdf1bbef71df532e62fd65deddf52db8ffe9dfb1e1eafbf7faf74999be7d3ebbda7d5beb4d73b87be9ddf5ff5719bb6d5bbf98ff5dd6bcc7e7dbb5e6cbc5ff1eaed2badbe41f0eed6cbccde7fff9f46bb4eabc28123f81bbe7f8f3fdaa7cef7c7d1468dbfbcfda53afc7dffbe5e2fe5f9c55d3f79936738a6a5f725c5f86ddf1d21affd7ddf7b7fd3ede11aff4f7fe2deb3f636ae96261add86ee5ff57fffffff9bff60ecdeee8ee5d36379be492fed830e99756f2747aeefc5d06fb0b787b4dd3ddf5fb27ce1f0fe659ce7f11ffabede5dbec71eedbf3daf7dddfdafd02161df7c6fe77bf2bc9dffceffaff5fb5ec349fbf8fdfdf67871bdef35dbe448afefd512a71b7d9b09e653ae59135ee9eb9e7fabb0cd79a30e3de6dc4a54daade5dd848c56f15a7d7d1fc08f897f8b38ca5acbf6e613b3fa8e5dfa5fce96cf0e2d33af7a777f246c5fffdb0cee7db3cf79f79e71ebfb3e5c1bae1c7bdffaf2cb58f9fd837b9317bddb94fd8aeeaad9beb36ddc9eb08c1dcd3de869ad7df4b61ff635dd97e57bec1c77be5efbc9fedf997f5eafdf515654d9524d7fe7a38dcf3ed6d99ffdc3ed3f2c377fa770afa9f9fed7eaff64cd5dabcb4ef74dda9ad7adcbdfde357fafd3dabef12d2b7a76077dff6e99efab01c83d2fa7fdcc6d68ad7d697bdbbc4ff : Nat)

theorem tree_7_06_zero : tree_7_06.getBit 0 = true := by decide +kernel
theorem tree_7_06_cov : allCoverOdd tree_7_06 7 10009 5002 0 = true := by decide +kernel

def tree_7_07 : Residues := (0x39eb576f94cc094f4d7760ca96ee9b61be7a6b6fccb87f7f4f363ecefefffb7ce7276e332feb0b72efbc9f9456e3ff9b39fecff7682fbbfffeb5bbd07afb5cd3e581f7932fcf6ec76f44ff5eb77fa63d9bfdd7ff85cf206df55aadf65f14b7efef312a9217f5c753a8eb913f57f77baba3f0d067e64994f7f9aaf86fb3b164ac731fdbb8ae7fe7effb790c78311ff7da653d4b7eade704b9de6cfd7eaed2ab3df7d7edef77491e656d545be66fb3f9de81e5efdfe23d7528ef6bea5f3caf6dc5c7b4dac1eec6fbbd331853d73f3d5b9d7bf5f7df5246f42bfbfde0699b6a8f3d9e9c7fed1d8bdb47cebda54fbbafeb3d4df1e7e6fdefbbaff7deeee7b92a1b778f5846eedf1fd9fd67bffabe33a4b36dba692ddbfdedb9d6fcd9fc7f6374bdd4be5d69bffa4e79ec2b5bb57a032f82beb31d2ffd0de395f42f9f9bb33da79bcc1b372077694fabecf7b1bbe5d039dffedbd8f477dbfba4cf80766e9ddb31b4ff97abd5cffdb6c9524f9ffc3daffdbdcede6e8f92dbb9bfced99f1e1f6571798bdea33cdff726e5b97cf243f9edc0bbd177fde22681b2c669ffeff2765fbc8fb8e873c5eadf7ccff462ecbf49ec57b7fffd4deb6ce7a7b08dbd5cff1f1133575bb3ead779bb9a3fffef40db7d7bf88ef35f77cc8913f2fd5bbf0dbc58ddee06f3d3c5f66859dfcb73256f7aedef0351abe5763cffcb479dba96fcadd797353f3fbf3eff1ffbe7fafdf97f3bbaede7a8e7a3ec35faadabb27f486f7513a3b84b2e7f68732b52ab8f7eaf4cb39736e5de72594e1bda4ded88f37ee61cfcd2c49644dbd7b3d3db4c335bd1debcba52f97a5ac95304d6eb76ba7e6bbc7b6b7a0e8cf759bbd699cfff138afecdedea75776c435211978bd52fe7bde7f4abd1e9884ac236eeae57b7b37f51c8fff3996bdd9aef31705ed6de3dd67e5d6ed76b20ca935a5e9f4a5d3d7b8bdacc32dbcbcdebdb2269234b3f38677ecf11b7b25bd8729a4e7ba76ce9cd32f57ef1d54ad4ce16fe74d21dc5c8aef612fe4dd5b55fac37c5e715e7b75ddcfe9fbf5fe7dff8ff7cfdfcfcace9ebb53f695db9e2d3ff3c6ea7d58ac0f7b75ef6a4ced3fb9a166fa3cbcf6077bb1a3db0fddabf4fc89133eefacf711fdebedb02f7fffc59dd9eeb57cddaeacc88f8ff3abdb10de5e736d7b2bfffedea3792fd37462ff33efb57a3ce171df13dfa6e4ff7ff96634d816447bfee8bdd03b79fc24f3e9da764effb3cc57bd19e8ea6f878f99b73fd9ddb49f1767b73bdbff5bc3ff9f24a936dbff3abd5e9ff2d8cdbb9766e01f325dfdbee2f1bdb7ffb9c0ba7dd8def37d5f296ee04ecd833d9e5bccdd9f9f42fa9c7b0bff4b8cd7d41f4c05eaddad4379e725ffd96ba7d2bbd2ec6fe3f9b3f6b9db7bfdbb4965db6cd25cc7d5ffde6bf9bf8fb77621af1eed8549de7777beff5ddf7bf67e78fb2bcd7f5ddf2a5bd73e2dbd1b8b7fe3979bcf156d99607bfdfd42f624afbefafdeb9dabcfcebca18ccbddf6377835b2de3a3b6f53cfa57d6f714aebc47fbf7a7817b9fcdf667da2ab6a67892eef7b7ebefbcd54b757ebf367b9d20e7b57ed2bca65beff88c1e309edff7e7fe751ddbf8ce35268dcdf61f559fef299267e60b0fc5d5deefeafc89d715cae3afe849548cf7f7ed28fa6fb55aafb604f3a1ffebbfd9bc65feed7aff22f6e376f3f4c9ef81a7cb3adf5e0bddad7fffddf416eff37f9cd9ffc76a29f93df74ed0d7f4cc76e4e73edfff7f737c6cf2fefe1d33f6d65e7d86d977695306eeb2f2903329f6ead79d : Nat)

theorem tree_7_07_zero : tree_7_07.getBit 0 = true := by decide +kernel
theorem tree_7_07_cov : allCoverOdd tree_7_07 7 10103 5049 0 = true := by decide +kernel

def tree_7_08 : Residues := (0x4a9f7f3db6cdb3fb15b96bdfdc60ce62bf6fbc9d47a79ef197b93fe537eacae2af7bffbebf6bfb49f5c9c7ffb6bb8d5abe9ba33bdb7fdf5fcedcf3fdaa6aa72d32379dbf2b42f2bf9fe6b9e73ce2af51bae2ad472b56f5bd47fe7f70ccf1b58f7e3b56736bc68fefe60d7b7fa0766d3efb8bf9dd1fbbff7fd98ffa1d584fe5cefff73569dfe770b17c0707316af7d9b2ee83fdb04fd9b84dbecfebecbddec9c8df4ffd5f5fe7db3ff2e7ccabb70b76df3d6eb7a7f763d7569909ff23145eceac35ab2bb25fdf3bfdf2eafd5f18e3bcc5ff63f7fdfd679be8734dcd75490ef9a6e6a162dfabf59fde7da87f69be74f0b59bbae2fd7352afec46736fbddcefdbf7bfa3b32c5f5f56d7776fab97a61cf5edaf68cea8e3bafd669e7cdfe147f447eb33973befebeecb397cf604beafcd9ff463f7bde7e02a7ff87ef1f4f57aa35cdffbafb5b59b3fdbf39aeafdeeaf9d7acdb17decfc5d6fbd6c97fc953a536fd96f398fa39f3a3ba6f93c5ecc5c7bfff45fed9a9eadefd523231ddf0f7fdaa9ac4f67fb57ad6fb5bdd6ffdd47ededc79fe0e1cdb87af7bf5bb64be634393317fd25730aea6e6b9a795db72348beb3e77c88df3fae9dfb4c55fde59bd775cf2f6dfe9c03ce7e9f90ee8be9cb1e7d3dbeeeb129bdf6a0eece7babb886b7a2cab50fffdd76c2ff4cbfc75b76bf40bfed6ffeffcffdfed5ee7dcaf6ffa3d3d6dff187d8a1cf2ed75fcabb67ebde2bce273e7b9c4c6aab7eebafaf4df86fbe7e36a69bf8d156ad8a1f37d7046b7fa7367bd3af6bffbb937d2d8b667ba7bfd3bb9f0e7436024f2f45ded70bcd2dcebbec8b8dcfd5ce7716d99ea825fcfb9fd1bb40fdffb753dafb8e28a8455ee9c6f7d07f3f8ba533fa56fae2bffd475f6a5fcca5d1fcfe0bef63977aa2151471df5bcaedffbf02dd8bf9df3fa415799b68ee73abf3b1d137dd73b4b3d0eb7ba2f4f2406c2e70f9ddcbfde5de66d1b4bec9ddffd6f5cbde6ce5fed620ebecf851b56a8b1fd9656c7e7df61fb2f5f5d77ed5563239de7ce473d47bd7e6dd53faeb74f3851be18ffb6bcbc5ff6f53be77ab7fbff3ff7ff6b7fd02fd6edae3fd32ff436ebbfff0ad5345ed611dd5de7377056fbd948d777dbcbe78d397d17709f97e73c0397fb6f4f3aeebd9a7bfaa32dfb975fcfb113ee7cd7d12c4edba9e59d6765750cea4bfe8cc9c2c67d26ddafdef5e1db38707f9e3b7b7e2bbff6bbdadf6b5eadfe6f235955bfef0fbb8c4c4abf7b57959b7fa2fffde3a337a3c9f65dc5cf9c5f19cf69bf6ca5ca93fe936bdf6ba3f37be8db35eb9f577bf5759cfdbfcd9adadf5dffb3ac55eaf2f8f7e1ffe5407e7bdefc62ff9b3f57d206f3e9cd377d7f7dce9ccd7e22fe287fb3e7966bf5dc7157316f5b7af3865e9d5f6eeeb6afafa34cdc5fdefdbf73bbdf6ce6237f54acebf475dd9ad0f2e7d96fe15be7bf9afd5fb468567659f7092aeb3b2ce17d9e6bfbfefc6ffa33dc718fabf574fbfdcfbfa4dd4d5ac35737a28c4ff90996aebc6efe5ed76bcfb6ed0edd533e74ffcdbe7fafabff2fb13937bbd37d7f37db21d9bf20dbfc1774d9bef568ce0e03e8d0ee7fb96acefff73a7f21ab85ff19bfeffddf8bb9fd1df7cb66e05fedeb067f7f163d6ce6adc7ef1ad8f330efe7fe2bdaf6ad4e2b5475d8af5473ce79d67f9fd4f42d4fdb9ec4cb4e55655bfcf3b73fafbfedbdcc5d97d5ab1dd6dffe393af92dfd6fd7dffdef5475357eca7fc9de98f79e5e2b93df6fd4673063bfbd69da8dfcdb36dbcfef953 : Nat)

theorem tree_7_08_zero : tree_7_08.getBit 0 = true := by decide +kernel
theorem tree_7_08_cov : allCoverOdd tree_7_08 7 10079 5037 0 = true := by decide +kernel

def tree_7_09 : Residues := (0x7ebdc1bfc3379d79f7e772f150dfcfbf6fffeb05fbeab49eda4ff7ef7ec37d6ffef4f73c2f19c3e35bd5d7efb2e6f954ade17347cff8b56c47ae3c33ff66b8835e8ea26f3f0a57f52a55eff579117d66d6abf5cfe2cfdfeedff9f5bebf04defde75ede8d6e06efbeee9d7d3d2a1c2c4f91d5a6dfe06ff72fdd7d9ff7b7acfd6754b66100f7f3fe7dd3f57f13feaed56feedc8bc5fcfb5e6822347157d9d797dbfb5ed775bbf42b3d969b33d7f3b537ff8b7ffeb0d5ef35e9ffffddfafdfdbed7ccebdeecfb5a6dfa4447fcf36d705ab97ffdbfff79e7da27cd9b24977ef662ac9a5a6d75957ff458117bcedefca0c9fa31b7e7aacdab336feece45bd42dbf5fc7f975f13f9a8eb4d1fdf0bdafeedfb345ebccab7fb306eb28fed5fe7ecdbad06fd2c9de6dfef16eb70f638350f4eb03656ebad8ffe6168ff8d77dc9aebaccfdeea8ffaf74e7bbd9e9f9682f74a7f7b6eeb7e14a6cfdf5cfb9deedabdb8f1b6c226ebc6622b990ffb8992eeb8a49221cdd68bbeb2df75fb89af362eab52fb529fff8e9cfffb26bb2dc65833ffec7a4afd75296f15f07b881be8afdbd7eb3bb3ef2fe514fb3f4b3ebfbf7fbe7effc51fda2bcb94bfbe5f03446f5a97decf3faf7e9abdce43edb7bf6fdfea8199d64b26efecffeb3face3ffdfcffcfcd5687cc7dfbde565ee507dfd0af93f5f7263bbe7fd94ea76537f6b2d4f51fd91aa0f7f3bfb7ef9d7907b43ddfcc1fd167e4aa237fbcc8f3f2cc75b34e09bd3da6af7f5cc4f8f1bfa9f47c6da4716becef9d7b7fca7fbf9dfffb2cb53a363bfc21ad60ab8fd4de1b78c31bfb669a9f7dce364e870c43bf82b98dead2bac6f68fbb774cfbdb9b6bfa1dd71fd7a97bfaef3f8683dae347d7f45c3a2febe2c75bc161fcf75fde95ebf8ebb85fd6d9dbdf32eeddf16f635d4b57b19d41fdc230e1726c73bef95966dfd8c31ed87b2bf1d506b5843fdc6c5cad34dfffb9fdfe53fedeb9f737d68e25b63e2f95fd8f1f233afef565bcbd9072cdae334fcf133dfec45527e68bf833fbbc2de09eb9f7edfdcfef05589bf8af2b4d6feca6e5729bfe7ddc64efafc9f50bfbe0a77a6a7bdfbe33e16ab3f3ff3fbffc735fcd7ff37f764d26b998157fbf6fdedb7c273bd597ef5fcf37be95af622c0fa7dfd29d3d45bf8a3ff7e7dfefdfd7cd2fcdf28a7f4f7cddcd7ebdbf517d811de0fa8f694aebf525e37ffcc1a63b4dd64dfff3971fff94adf4ad5746cf591dfaefb4d7dd16bb38449251d774991dff099d44663d764436d8f1dbd5b77b9df3afbf365287ed776defe52ef4169f979bdde72ef5ff1577bf335d7593beeb1ff16867ff1b5d76a6c0d72f0ac1c6f0ed768f7fb67b934bf60b5db37e7fab7f14d760cdfed533d7a2cdfb77f5bd0fbf8b2d7159fc8fae9fe3fafdb42bda27377f6ccd5b355e7ed8c5f93053f7b73de881a2ffea9aeb65a5935466f7ee924d9b3e45be79efffdbffe9d5a0eb6cf3fe2225fb65adf377bd733eb7dbfbf5fbbffff97acf7ab0d7ffed1ffecadcfebccd969bcd42fddaeeb7adfdbe9eb9bea8e2c44167adf3fa3d13b77f6ab757fc8feafcbbe7fcfef00866d2ae6bf35edeff9bebbf4eff607fb65ab89f2343854bcbeb9777df76076b17b7ae7bf7b20fd7daf9ffb77fbf347f3afd56b66be889eaff7aa54afea50fcf645717ac11d66ffcc3c75e236ad1ff3e2ce87b52a9f674df7ebabdac7c398f43cef2f7ff6bec37ef7eff25b792d57dfa0d7fff6fdf3fb0a8f4ee7ef9eb9ecc3fd83bd7f : Nat)

theorem tree_7_09_zero : tree_7_09.getBit 0 = true := by decide +kernel
theorem tree_7_09_cov : allCoverOdd tree_7_09 7 10039 5017 0 = true := by decide +kernel

def tree_7_10 : Residues := (0x4edc3ca1379b31d17f6ab54c6e2cfd87dda9793ebff8fdfbee474fdb1f379c52747d7fb39d1efeb8647fffbcfb77ffb9afc3c7f96b27faf278ce97fdd6c88bf610fb13fabb8dbb5f777746df57dfdffb31aed37e3efd3ffc7fbddaba9fb4bdfb65cb7739a5462dfed7dac79ee9eed4dda797fdfd97aa513f8bf9ab4a4ffdd8cc81af1277266377b676ac2fa2dea8fbd5bcb39fd9efb3bd7d59ae3639fe3f1bcd4fbfab992cc3dadaf89b9387b6d19ffdfdb5f9f57d763fdbfb7d25cfd4d0edf86c74eb72f9c0ddd6f27071d1d903f5f3dddfbce26f9caf696fd3eb394c6be75ff6cf4f84a9d3aab67b9f7ed4faaea0ddbb77bba67ba9fef241f1e4d4e2fb9a3ba9f985bf2a5fe8e653dbfc8b1666dc1b36c4f63dd77fef85b7bffbdbd115f7abf3ebfd66df6fec6ebdf5ae97f8f0d7eff3fbbcadbff83e24def7f69f5dabf726f87fea047fd0bc73c4365ede5c7f0cacf2ece95b7a4cfb68ccf19cf1df175dfb5d37df4bf578ffb93bfeffbff066b637d77ed1b69b72159e4d93fe93775effbdfe6f92f37eaa51e57ea34fc2b9c7b6b1dbd5eed3ffe1fd7ff6f69e01d9d4047faf1dbcdfe0ddd2337ffee7ff5cf64c8bcb4ed289c747ef6b8edf75babffcb4fde95333a25d74e8b2d8d76a77f0f31bddf4d9c19bafafbedcc4d6f2de0b3dca2aaf577db49fbffc9d7f9f5eefd8b6f7d4bb636ffc5bf9cb1dcfcf2d57f75dbed5885fd71417f7f577fced2d9bf6b41fa275af97df18d5ddde82b37f8cd0f56ef89df7aedbdd9d2a638f8473b7ba6d73371965abfff5cdbf5eef6bde8e737c57791f2dcc75d8fa7f41e7dd79959fbf2edc8e8ef976763f64f5efd31b7addefc6fbdff7498b173e93e2c11f95fe2f70b6f74fb74fa3d7bbbef7dddebc5f2edf2ef6d0ef47fa9f88347c97ce8d192effbdf63f7bb5ed8cbf7af26fc6e6e9f71713b74fdf9a99ebbe782fe5f1bae33b4f89eea3ece717bd6f77afdb3afffd5a698ecceb65dedce21f1c654b9bbdb75efb91f76af0b31fecd417bbbab18fbe9f5ae45f82d6fd9b4b73feeafefe828ebfa11ab7dbaefeab4f3f3b8d39fda3ff6c6dd2bef6d1bf77af9feb93ffdf92dbeeaf55453bcd07b4f6b233b7df5f5d9839b2fbbd8cf0fee56eb1b4d172eba45ccca97bf2d3ffd5daefb71d6f7e2e3914b72d3d1326f3affe77ffecc4bbb07fb3db8f5fe202b9b80796f6ffebf87ffcb77abdb8d6de39d43f2c57ea78a557ecf49f67fbdff7aeec97fc9b279a84ed96d8b7eebec6d660ffdff7fdc9dff1eafd2fbecbadfbae8fb8f398f3316df325eda97374f3530fe3a7b7a6c23ce3d0bfe2057fe1f64efd5baf96fef7b247c1ffdb53ddfcff7eb0f1fe975afbd7637f6fb66bfd7cfd5efa88bdbdffdeda1f7feebbc6f236cd83b6668d13fdbca6717fa54fda19f95dc59df472b278f824f7f95de65ddeeddbb05755f2b7ef9de6d55cb9521f2f36ffae7d6329cd7cbf696f539f6473dfbbbcfafc09b8b8e0e4f6bbb039f4ed72e361fb70b2bf3a4bedfdbfc6ebeaf9fadbfbff98b6de1c9d91f5b5bc33499d5fdf2b3d8fc7f9c6c759abebdcdf79bf9cd3dabdf157b45f4356e6deec664ee48f581331bbff252d59fd1fc8a55e9bfbfe9e5bb2b779779e35beb7fb462a59ceed3a6dfbd2df95d5bbdfe3ffcbf7c7ecb758cdffbfbeafb62eeeefaddb1dd5fc8df086fd1136bbfe9731e4f5fe4d69fe3c3f59dffeedf3dfffe261d7f78b9cdfebe2e4a39ecf8dbf2e277dfbf1ffd7c9e95bbe1bf347632ad56fe8b8cd9ec853c3b73 : Nat)

theorem tree_7_10_zero : tree_7_10.getBit 0 = true := by decide +kernel
theorem tree_7_10_cov : allCoverOdd tree_7_10 7 10099 5047 0 = true := by decide +kernel

def tree_7_11 : Residues := (0x1eeff27f1ad99d77bcb6cefddf71bdf37cfd1ffefff3fce7a3debd359203bcddb1f3d5de8f8bb5bf7e9c7bc7dcf703d797262da4fc5a7f73ffe67f717ec85fb680cff7eff4c3df9efe349e6d1617f1db57da54c4be5dfebdce68a8cf1f53e916e7c773fe5c0ef66fb7ab27fb7fb74fbb6b2b0d2a8a68abe3fdbb7ff276c68dbeef3cd760ce1bbe71bddef6e61b35ffbe89eea7fffadfa790247cfd7646df693f96d66bfdff79f69d7765b4f2d72324e283fb1b1b7c7c699ebe7fb86dcf8ee97edbdbbbdc38fef9b7b407fbfe33597fb6a2cf0b7afbb26b88ca7fff327cf9ff1d1c2bbb80c3ea7a6fb41bd227e48bebfe38bce7bebce3919ddffcaffefe48e7b73befd693bf5d6eabf327d57da0e3b3ddd76eab5f6696de2557def363fc7425b6bc5e9dd75457efbf1afc1dfcb76d1b2f7e9ba5bf43bbef01b9bcf53c7271eeefbc8e973e9d93a5fff4c25ffef7d565f6e7af876c7ffe77ce65178fb7ee1debf5bdc3ef9dc3eb45ff21bafc71ff5169e8b42ecdd97b6e73c3f6c17bbe761cfcd94d45ed7ff31fea8ffc75feb9caf7fef470fdbaf7cde7fe5f9d0e7ac2a389220dab3ef9fbbb5fd1d6a5ecf11c89dd1aab72e2f976fccdbfd6fa2ea769b9afc3f39d0f5ec3faaea64ffcfc1df9d2fc37b1df7513d6d04bf1f114fb38fee916bdaffdd46f47d7c55c934d37dea3f77f7edffad7331ff7ae97dd9ad9713fbdfffa3dd5edeacbe4da49584e370a6f63d2cfaddb093bf8faa62b73bf82e3ab3f7f5c2ad7b5d7fa28b59abb03727cbafbcb7f7bbced6abc3aa75adaf4fef2d8bb3fffdbf7de1706dfc93feb76e47cfbb06bbf6cba63ba33fdb7beaadbdeb2bbd4259e7ce71477fa9d22fdfbf1c7ca825fe659efdf475db9aded676eb8befde699fe9054f8e3f7efd12e57fb8a39cf9e690af7535ef6d55f7b6ff31771974dbf758377cf89dbb5ff24fed83a1efbf6ffff3746d3dfcbd6d6b9570f55adcf77bfb4f7d74f93b037566b4517faeb7ad50ebfbf3571d07f73b51957c7f72436ed7cd2f1bd943b1c86a496c9f4d5edeaef17ffef7f23a6d66efa5d7bfe333ad7fedfbfbbf15efb2cb24ea8faf8bd8aeffd6f5a25dfc737ca23e3f482daf22bbee37b0fd2e7ee0fcffc995d57f0debc2e73f0fd6765b95d17daff6ccfdba7d1d3b5562ee44e23cde95ae2feb777e7df356c11247150d79c2e7e9ff9ecfbd76fc38bdffbd4e75feb8ffc55fe33ffade8aca6cfce1b9f77a0dbf0f39db7a6ecdd0b45e5a2bfe38fd7613fe8b5f0ee7df0ef6bf5ee1dfb7c7a299cfb9fff8db87d79dbe9aafbdffe90cbffe9726e5f3a5c4f7ddde3938f2bcf67603df770bf69765fbd362dbb4fee0fd63f7dfa8abaee5e8f5b690b8ff1b3defaa91eda59beb55dbaeef371c16faaf933f55daebf725afdf73b79c49fdffd4ffeee6271cf5f79cf471ff5f449f912f60b7d9795f0c077750e2e3fe7cf933fff94c4759377d7b43cd15b7fa6b31ff7f80b7b67dfc70ef776f6dfa5dc7ced877f9f5e658f8fb63637f051c9313ad3cb69bbae5be7bfeff59ada7f25bed89bafcf8902797ed7fff95de45f7feb3619dbdeef639f761cc1bacf3ddf6c58db93ffb76ff1f54594552c3535b77cbb7fb7f9357b7d9bdc0e9ff3b8f9da25f2be3cc5459cef5fee9f48ca96fab6e3fa1a2d9e4b1fde7ef0cbfdfbfcc05b7e84dfa3bf99fff3bf968fc96d193a7af03bcef8f78e5fbf6b747c5eeaf3e36ecf70126b2f5ef179cff3ffdffe2fcfb3ef63beefdcdb4f7bae66d63f93fddf : Nat)

theorem tree_7_11_zero : tree_7_11.getBit 0 = true := by decide +kernel
theorem tree_7_11_cov : allCoverOdd tree_7_11 7 10061 5028 0 = true := by decide +kernel

def tree_7_12 : Residues := (0x7b49f876fbeeeefefc9bd1a2f4f63ffa0f2953fcfaba3fe7f56b0aacbfaf9d7b262df181a56c5a9eaf5fbca3e9bf7f277bdf636dfd15d8bfffc7ef332dd3b56e95fe59d82fe2fb95b1fff779857a4b5bbbf7cac7dd3caac5bf7c8637ac1672b7cde387e6dfd7d47fda1efddf3f1ce6288cdf7aed4f17f1e7897a70add66bc3e7c7facfdf7fefcef3b5e1c3fabbed7dfb7857fe92f71f779bf47fce9c7bfdf79ce378772e7c0bdefcfbbfef5eeb76fb9d9d2ffdca375ddcf8fddd23bf35bbd7de97fb3f8f77292677fd75cddefffbf49b09e80786eaf9dfd5e4bdaea27b4082370e37bdf0cdb8f1625bd1faa2d9b8eed71e4ffceeffcabf3f46eb8fc6fe0526dbcf4ee70ec3166e5b5dabbe2b9bddff99eb7fbbc5f7eb89979b4680dfa77adfc3fe1f2ff68a18c77ceeddff1e8bf6f6ff75fb242dfedabbaffe6d76b33bcd0fbcc65efe5fbee4bf773f3ef3911d9bd59fd7bc7efaffe9e2bfcf3269fbb3cfd47af3eefafea843bdcfd75852ee1d5e2ddcbffb17ff3b5fceda3fbd59df9c776d3e6b636f7dff9ddf4df4dba915abd5c25392db72d02b7ef7fad6e6e9058fffe6ecd90592b78f17cfd67809debbdbc9fdfdff31cd3ebfde7dab6fd53ee4e7f77d2c93ad171fa82affcfdf7fd96c9297af54d2dfdb73a6cff697eaece79fed1baa7f161fb5a8dbac7afdfe7f91bdfe8d41e0d5c6fc2f2fddfd7aacbeaf254c5d6a69f9f2cb7de447177ffbfbef7d1d891ba7ff7f7da7e562f73b4fafefd0f6fda96d4f250cdbe3b6ae919f4d4fcbecb61dc1a773a9bbbec2e0ecd9e9d732d6ab4f49ad57c976f5d3979ddb3c6ee37d3e1dd7fb777ef7aebfcf42cb07e4a5dafb997f75bb950e75dcdef45754ef6d7d6b96df6f9653a53fdedbebd7db7bfca5ca69f6fb69d6beb6f72aea2f7b3bae70a9ddaefe99df5ba527e0d342f3fd75ef7eeedfebb87cbec7763cdbb9e9cbaf6e93eab592f2d56b4ceb979b3707437ddd95cee583b86d37d3f2b2f989756dc7db30a4f2b695bf6f0bf7f5f2dcef46a7e5befeffe5d891b8bef7dfdffee8e227bed34f9f9656ba32a4f57d355ebfbbf4f43f63ab0782b17fbd89fe7fbf5e35db15adf868fe55d8b7f9e73757e96ff365cedbfb4b2af5e949369bfefbf3ff5415f8e8b5c934beefe7277cabf6d5be7bfd7cb38cffbfbf93dbdd7b901e6bf3e8f1ed49a09b3767fff1a097676b5fef7ed40b4edb49ca43abd5a895db2fb2fbb9ffbef6c6d67cb6ee39fb9abdfc5b73fadcffe8dffd3bb47ab8774a1aebf3bdc2157f5f77cf5e2bf3cddf964cf3fd4797ff5f7e3debf9abd9b889cf7cfceefd277dfa7f7a633df0b3dccd6eb67ff5dd5b7fb424dfaeff6f6fd178ffbb773ee318516ff4f87fc3fb5ee5fb0162d9e991d7efa3ddfed799ffbbd9d47dd5bada7668c370e772f3db64a07f63f1d762fcfd53ff773ff278eb771d9b455f8bda468f1db30fbdec70ec4102de4575bd27abfb9f5761e01790d92fdfff7bb3aebfee6494eef1fcdfe97bebddacfdc4bbbf1f3bbaec53bff4b9b9df6ed77af7fddf3f7bd03e74ee1ec739efbfde3973fe2fd9eef8ef497fea1edfbeb7dd5fc387adcf73f7fefbf35fe3e7c3d66bb50e5e91e78fe8f2b75efb31146738fcfbbf785bfe2bebfb67e1c7b3ed4e6835ec613efda3553cbbe353efdddad25ea19eefff8da9df47f41b9a7fa976adcbb4ccf7e3fffd1ba8bfb6c6fbdee4fefd97c53dfaf5795a36a5818fb464deb9f5fd3550d6afe7fc5d5f3fca94f05ffc6f2f458bd93f7f7777df6e1f92df : Nat)

theorem tree_7_12_zero : tree_7_12.getBit 0 = true := by decide +kernel
theorem tree_7_12_cov : allCoverOdd tree_7_12 7 10111 5053 0 = true := by decide +kernel

def tree_7_13 : Residues := (0xf33b869af0ed35d6fb638d9f1d8f1f97fc8fdbaa03deddedeb863df6de23b456cb7f6dfe3ade1efdf5bd6fcd778bbfc57d85e51a3cd4fb7c2befe7fdf3dad7dfcd3cddd66ef9eea64f7da72d766cffddddaeedbcf19456fc3e6e71e73d6f7661fa0fbb3ebf7a6b9db5fe9ebdebbec77be7bf1fdf67df5cb3d55e4c1bcccf7d89af0b569e07fdf72debc7034dfdcda53fff4cf17dab3bb7ae6eba7cd260ffe74beb7bfabb9dfc9f4d1fe9da96d412a758f51c66affeb3fec86dbb7f63fbfe81a8fdb7f47dbfaae4efceb7e7eea77f8febf3963ed59a176d1a31ac7a0bbca79df3ffb37177f9875e5b29e4eb395bfea89fbe7af9bfcbec5fdbfedd2ba2bfae4ca777e8f0fe5efa8c75fffdd33ea7bfba57d6dbfbf304fce526b9ef36c2bb7eb9f25ef7c92daefbd592760fd1f80dd12f36e65b7ae42bb3bdedf1a9f0f6b77bbfaff371c25ff66db26cf8a93ff54cdcac6dbba18cb7bf7fc2769fdb37bffdc9d6565e4eff7f9cf79f7949ec513b73e92734a5dd64ffdc4fadadbfaef37edf0befe6761f98be6fd5ffb96b76fdf2aa9fdfb8c8436fadfd3ba7bfd0fb3b827efffd8c5b7d2ce6cf7efe34ce0d3d2a3abbf9d6f3ef557818e175bf97bf6f847f7d92b40e3b076c9faddff5eb5d4d9fe9a95b76cfe8a355af040c69837debbb79afdb57bfb6f3a7fbc7abfe982dd873278f7ffc23d6eeae839dfb1d6f73e18bbe7d0395ada7ff0ced8ff796df536a0f8f4ef97f7fedf7765ea596eaf95cd74c1fedb67bf26b2d372ef7f7095db6dd77e93ddd84dbe4b9516bfb9f4b67ccd105a6a71af6f866df4c93b71eb4fcff64eaeeebcfd0c156ff8bfb92ee5f788fbf75e69bb07bc86cd7af2b43b32eb7a1bd3f835f7529b2c49f179aaffd1e535a52deff1fd535a1e3dbfe8d6741f5f1b2a49fbef7df9254d8faf82e6b17fdbc785acabf8ff7b4a5aca78bff559e8f9234d94aefac1fcbd85ed74cdc2d4f5eb3613de0dd967aefdf11efa7749dfd1ff6a830bf3d7775726ff3f2d78edc932fb661f6f58e565a08b33e6d2f9dfd68a9d27db21bbbc97eebb6dba90efef74ecb4d64fde6db7f832eb3a9f5769a57a6eefb7fefe9f72f1f056cafb69eff1b730ffe5b5a9c0be7dd187cef6b8dfb9c175776bc43ffef1e4ce1bb4197fd5e3dfe5cf6dfdeadbf59eddd7bec1963020f5aac517f36eda9597f9b2bad7affbb5f936e0dc702d49befe21f6fde9fdae87181eaaf7cf6b9fdd5c54bcb0732c7f7ef36734beda31bfff7e41dcdf0bfde5dcbfb5f6c2131dfbf9554fbf6ed69dffabf67d19f86e67f7d0fb7ecf75fdb5b5f23bff26bba52ce497cedc8a37929ef9ef39feff727a6a6b93bffdecdbf96e43fefded3185ddb6353b32affc951f364db66ffa438ecff5fddeed6f0f958fb7bdcdd4275eda676cf48bb01f8bf06e49abdf75b493ef7a4f9d7edd436cf79d64a73f20cfdfdb6bea5dfde57ccbbfffae315f7a7f0f17eee53275fd45d4bb7fdbfa37d3fd9f5e7df9157fda9cd72794da7ae19fee8ecdffcfb9e53dd05e358c58b6e859ab7c69cfd7f1fee577e7ed73f72755fdbe2fedbf15817fdfc6feddb6137fcd7ff56638af1ae5482b695b97f8b2f93fb9dd5fded7d2e7ff064b3e5d7675eddcd5be8f32fffca5b3bfb2c0e3d7b4efbfe0796ad0f591bef333d8327aabcd3afbe6fbf8fde7dee37dd7bd797fadb9d65efd7cddf05f866ef6bce78e767c3f6a298f3db775bbbbff366eb4e5bef265779f766bbb3cb3fbeb5bcfbfe7f7d43edf2b3c58a7a1bea3fdd1eeb3f6bdafbf787b5c7fb6fed36a2dc47b6fbc61d7b7bb7bc055dbf13fe9f8f1b8f9b1c6df6bacb70f5961dccf1 : Nat)

theorem tree_7_13_zero : tree_7_13.getBit 0 = true := by decide +kernel
theorem tree_7_13_cov : allCoverOdd tree_7_13 7 10459 5227 0 = true := by decide +kernel

def tree_7_14 : Residues := (0x1fe697ef6e83dde72bfbd2ec13de085d78168beefaebd343524b8d7fd5cef513d8ace830fbf5fa54df5ff8d295db955e9ddbdfeff1715b44ff4ddf7b2ff6ffee15eddd479f171ffcdf6dae3140abbefdecfecaf97fcfc9fafe2f7b50a5ffcbe757ee84cddf81ebda9f6dae6bbef5ffdd25fd6ff6b37f505fffec59a45dd1c8a51a65f0eff57f6d7b55cfe335093b499bffe3fe64873b6dcf7bbde3ce7ffde99de9af720d9aef59698a7f89fdbaf0eb4bfdd51be47e92a5f73d9c4f64dfb6f2fdb7fcfa1aeedfaeface7b7f3fe1ffed3c6c5830e7fff7efc6ba8c8ec7882fda58c119fd6dfe3df2927e97eff7af97ffa45bb6dd71ebf8be9ff30eb1ffff6ae2d76ed009ddb7506c5fbe75fcbdffeeffe4796bcbdf79f638e6df4f95fa4f5eddfbecbaa7654f4d996f46bd6a8a76cfea82cdc913b6cf6e78be3a37fab3eeedfeb9ebfdffcfd497e6bf1fbdeb5cbf38fd6fc5033f3d7d1c7e129bce8c36d82373cfcaeec5cff8ebfd56b71b0195ac4bd4d7facfb5d6e740ed6cff3eb7fd9459edcbf5ccc7d8fe832fd701befd78fb5fd6d5a64497e47762e3918d6bd07af3b877798ff1b5d7a483fbfabb59ba392c6baf52d843cffbda8559ffdab665ffffb69e6964db7b09fe34fda0acda24bed7fbceff55cbafa4d49deceffe5e6ceda9abf379fff41d48e6f52f376b4b475d733667de7f6d9bfbcebaed5df13e5b36bdd139ee5cd4eaeadd72ebf7ff7507fa0fab635fd1693b73b4be73319fefbbd7faf6fbfd9e36cdeedaee45e09794f4beb6cec4f1bbbfd7dac311b22bbf5fd17c17fb54dcd9adbeeed39dbaefecfffce8defcf2ff229964f6eb7955dbe658f91ffbb38e9feffc0c367de6f1bc85afa67c7dfdfb6787e77f6f23ee6a75f72bb37d68cbd3bee3b7fef18cc63dffb71df72f4c5afb3753beb959df13dbfb9f879b7efef8f997d684f63d9ef9b0c0ffdfe5c7377fe27c699f6eaa7b5dbc9a6513fd3cfdec5cfffcdfdd76e72dddf6d66cecab7fa0fa2febf75136230d6faff7763c8dcdb5f4bca7a41e89dd6ddecdb1e6ff7dbd7faf77dfe63339f4b73b725a2feb1b57c17f82bbffbf5d3aed5d5cace9de722ef5b369f23eeadd75cf7f66dbf9ef99b33aeb8b4b5bb3d2bd9c4ae0bffe7b3f5656dcd9e9ffdcdee4ac97d74eabfdcf7fadf4916cd416fcb1fe437b6c9a59e5b7fffe99b56ffe6a856f7fcf086d2bd758d271766b757f7f0497aeb63fc67bb8773d782f5ac6271d1bb89fa48996adafeb7c7afdf603afd305fc6f8ccebf4ede68a6ffb5f3fcdadc0b9daeb7cd7facaf48d6a60363b5aaff5c7fce8ddd4fcf3b106db0c5cf6521f8e2faf3f3028fdafc73f4eb5ef7e3f59fa4afcffeff5e75fedddf357fb171f479dbcdb7224ecd055fcdb9455af58bda66cbca9b9574df7eedebc97ea7cbed9c71be7bef4f5a789ffddffef4feb9f7e8d82bb6ee402ddbad1d5bfffe35c33fe5f47f5e3aedb76897ffa7d7bfdfa5f9253ef1fedafe620c696fd0478dc4c5758fdfbfff9c3068d8f2dffe1ff3fb79cd7dd7eddd617cffb6fd3db7ec9bc8e6f3be9525f89f62aeff4b5c3d76fe47f9465a6bdd66c13bd65ee65efff9cf1ef77bcedb738499ff1fff664b7242b31fceab7adbfabfdc3e9962944e2ee89668dfffe82bfb35bfdafe92effebdf759d6dbe56f5e07eecc85dfab9f4ffe942b7bd1fd7e4fcffa7d4dfcdefdf7540a31d6dbecffe3a3e78aeedea1dffdbfd37beecbfc8b6a3a3fdfef6ee5eaa76ea52c7febeca97ebf7c305cd46f22bdceaffac7492b0b2f5d7ddf45a07ae841ef20dd2f7f539eef05dbdfa59ff : Nat)

theorem tree_7_14_zero : tree_7_14.getBit 0 = true := by decide +kernel
theorem tree_7_14_cov : allCoverOdd tree_7_14 7 10313 5154 0 = true := by decide +kernel

def tree_7_15 : Residues := (0x1b36cebbfeeff76357f4edebcbbfcfdfd7e9b1d5bf9af7fd5bf6e53f62ffeba30c5e98677e9fef79eb77dd00ddffbff07f5e7e3ff6afc6b747ea9efd96cadb46bd26ddb99154fbb4fffd53c7746d2ff6c5d97ef8dbbcbe7fc2ff0495257708376adfd9dbdfead7edbfa9a6e81740794ef36ffb0da1e5ffefddf7fd0fdfff2f51c6fabfb738f65cf51b22f7af02c6a6a59dddbdfdeba1999e7cc5b95ffdbae7c167edd34e55b6ff8331aed87ab6f58fddeebf2cfd3d61bd746ea54ffe56efd48d5dfb165d90b2a7d051f99faa7f6bc9fcd5f6f7ff497b27ae4deebfe9f3a84092dd375d1f73f98d47fbdbf7a9d58475aa79e83dfea3bdfe2ff679b81bf6fb27fd6aedbcbff4e3764f48099c6fef5b99bfef76d313f4e67feccc96f67cfb7d157fef260baeffacf885cc3ce8d82eec1c736ecddcd13bc3def4babe848e97fb5d1babbafb9e53b3f95ddfaf43fdc2bfe354bbfb891dedc5fe0bffa10b5f53a7ced75b7536aff0973f7dffb5f77a9deef1ff6776fcedf6be3fdbe3b83e7f7ff15eb53b7bbfa58df1f1dfe5ef61ff9d09ffbb9efe3cb4f8dfffe9efdb3c875f1bbbd967df7b8ffb7f7e972bffe2e511fbb5ade9a9adeca7ad84cace861af99f4e779fdd97f71ffe7bbcff971ff6f2b89bff90f29fd84b6471b08e78ff8b65d15f729ba9175e84c7b1c7154ff395ffddfee11f5dbb99d9fa76d11dfae5fdab6df39976b8dedcac69ba6035baa46a68bf4b9cbdf16ebd28f65f4bf67a77ab5494a0ded5760e3497c9e49ff4e35d5e337d7fea3476dadef926552de8f7fff48fd61b76e6af53b33db7771ef73587b37cd114b8956bbf1f8343fe743526fe77a56bfbaaa3eebf297dfe2fb8bbcdfc67b19dfe3ffc7bd1fbf50f7de9c572dff3ec61de76bfa7537fffb2ec1bef6ebd63d9c5f87e8e6f1af5dbdf60dd37fffb2b97f5b9ee18df3fed3a8e5efbc2bf7e2f78fff1fee63798fecf7477d1fefa53f5df15577f5a97b9fd92b0b9ff0b07e3f75aa474a22cfb3786b3bde3bbb6f3372bd59dbb61afc4bfffbc5ed2a9927ded6db8b15ffafb31eaeb1cbfe49e4fa4b1c1baadec14a4ab57b979bf4be9bc52f5da3ef4e74bf459589576b0197658d4edec75ba673edb56fe9d7ee22db97e6e6776ebe21dfeeffea73fcaa38e378c85eba257653bea2e9b47fc79c436389b486fe53c27ff64753dbfe3a7fcf779ffe3bfa6efe7b9cbe67d6185cd4c86d794ded6565ed6b77e229d1fff53a5fbfb7fc77bef9a6f7763eb84f36fde5fffec7cb4f1fde777fe42e7fe1bde9fee3e3ec697f77b72b5ea3ffbf9f0771f6ff1f5bedcfdbb9bfe3ddee57bbeb7fefbf3a43fd5b2bb6badcf972beb4217ff41fe8edee2477f74ab1ff50eff0bd7eeea7f3729e77d775762eb7fa5c485f574bdef0f722ceecddb38e0ddd06c5cf0ce847cd7fdd74193dffaa2fb7cf9bda4ccdff99cbf232dbbdff6676bdfd8e6404bc9bb1cbff4f6dd5aff937dbf607679bfd1fef715fef05e7956b886ae57bf6f7f8ac67f3be2ebb2ed2408573e5ff5dec9d7937a4bffbdbeacfe4f5bf957e67e282f953426e9a37eeac4afdda9ffca95d8baf61af2fcd3f5deefc6bdb5786dd63307fdb6a9cb2edf9a0f9d76ffea768cf9e666175efef6eee695958d03d7bd1362bce9bc73b7f57d8e2bd3ffefc2ffbeefdffe9e16c37fdb3dca780ba05d9657f6dfad5fef6e6fed5bb043ba92a483fd0ff9f4f76c7dfa6e8dbfd2d8bb8f2afffcb77caa2676ed92f58b6d4da6fde55f8bb58fd5bff1f9ebf83ff7feec02efbb5e7bdfe5fb9865e8c3175ffd1bf29dbf6affbd67f6ae365fafefcff74f5edcbfab1bbfddff75cdb37 : Nat)

theorem tree_7_15_zero : tree_7_15.getBit 0 = true := by decide +kernel
theorem tree_7_15_cov : allCoverOdd tree_7_15 7 10457 5226 0 = true := by decide +kernel

def checks_7 : List (ℕ × Residues) :=
  [(10067, tree_7_00), (10093, tree_7_01), (10037, tree_7_02), (10091, tree_7_03), (10007, tree_7_04), (10069, tree_7_05), (10009, tree_7_06), (10103, tree_7_07), (10079, tree_7_08), (10039, tree_7_09), (10099, tree_7_10), (10061, tree_7_11), (10111, tree_7_12), (10459, tree_7_13), (10313, tree_7_14), (10457, tree_7_15)]

theorem pass_7_ok : filterTreePassMulti 12294010362802302886444438162728586941215181894893900894142595967 checks_7 9999 2 1 [] = [7, 8] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

def tree_10_00 : Residues := (0x1eb87c08a7360180c08c48232acc10e058928540a8444888a61133a458ccf8208c62c9437a140804057c405f0403116117190538304c67583a485118182a065469a89980131a3a0fb0832c01202ac307504e39fe2486a970c02414a6260430886982312ec0081cc368b34118015a49c29f8ae94e1125424a92d39f46822031200046f0001e43060402c324bc8458c8e36961a540b90b02a9460542b185442356b1c14c15b9a2412a812395c153247811349028b0be18543512904182d468b848209617028c680c52b88c9a5342322c0804b42cbd1d14a8d8eac31707a333725c029fa01405e4a09542c1a40ad91a1f1045b8de6e2b1132080445082290c418ca941053be8082ecd0625a8d09241ed05721697a92c7c2c2880ba1a229810400e6047de1392025150c5966a0ef8315302a2600c74d62180d58ab620cd78a2aa49000912607af1418789645bc1e2011887d041742832180abb10f8d4810201224420941102c65407416297408a1c40633538ab804e1044c3422a14c4abd2126087494c21e68b460b408be2e91611eb06003072526399c4051a9705802b10d26887930e4b041c61368ad24a060430d12134cb62be90ca903a8be2849db401f51858137018bdb41e1232b031180486d60092ef0932ad749a3d3c05ab64826b0a1b76f7a8693e681d02057080f0086869096a2d90749ca0eca5c63771c9f099fe2f602099b2a0014d0acf14080db989139122ff440202a8186c0d7a796dcc30abc7181a9c92132413b0172e6ad06905ca012452774a41282471b6280b2bd25b2953ab0869156551aa258821eb83257864033386887f6aa01d808888422b5950dc14043865399282871b6475c58e1240f80a64cc93a552210029258e7443809219fd87082e792516a32149c089787d262b9c4cae089e60272e73c58840c38072cc0e9a9fbd59b69d2400c2a00825103e97ce11ba2a8d9122447042921582103472b1734d502a1250460405044e011be808802fc2f35072b4d195aa083815840a1614206a5276933ee51e10b5471134aa982cb46aa244686b87dec4f967c02a2a2e4b558690c5349f65c9110547622e04d7c21d3c824886de09ac111166a43f88dc2b7068fd43e15ec0e7702a448c2558a09231392848a07820d12b8423065000135efea6caab043074d480a3dd98e1274448804d5440886440b90c7bd31188c88a92260d0bd819819082220c86640e32862608e04cd2c128e180a9ab0a44a588d62763c24e46160023c2d6263e1207f3a60e00e008410994951c86b001cd581a44d0915302a1272254b2e92948810d58ba63d891025f21133c434480220ec9b7000689986cac000e106700846889a084f98003e0956c4f022b80e3470923240de8a46cc119d9a1209a0cc09cd2ee031b0c20da2198805d04001094080404d15428c82ca008c0728e3a1d114b462889682201a637112e1b681012c5c2146435f405314e480a32a7ac26e611e1e0ca10a253590ee87ae400eee931890a96101520ab4404254f64883e008094ab210916b23662daa688bb7aac952108cce1175293024c7cf085190056531080f5e294849278088402b85133760a08403f9e170a750029ba97578f8e0ca84770c51c3a06e60210ff42bc9f35cb7a0191cc644348d0d64c62241021016b72080a020204a08713000a8c740a6b4592b4493e25718b6a50984c56c04ccd6185fd91b008620ce068f11265ce8aca11ed3c1c421300e3f4820ec6980a008a522d3e9 : Nat)

theorem tree_10_00_zero : tree_10_00.getBit 0 = true := by decide +kernel
theorem tree_10_00_cov : allCoverEven tree_10_00 10 10037 5014 0 = true := by decide +kernel

def tree_10_01 : Residues := (0x41a6907411150410888be436a55f54741c33c0e291ac1164b210a408da012e449020e454ee7b248ac404d4c75864404ce8b44086b0b3a041912a26c6f02830805080adc32ac42415317b78a4f0613c88141741528c0666492c128f3c886217a1fac9990585d65e244127402a0496a206120a2e14ee300000001d0cac04e442a0048570a481f888d81a4946915d727ff3a02404e864f385609290543c0a8c3d449367170a42933424cc913fb386feb4429f0400ac8a48100f822d3c9394e4013421053d2864bc6bb61668e8268eae2454a1d18b0e014292906151c029427151012903d98a008c3ccaa0c44e0552986269051e20402241cd840a90613062014df0932b906d92513a9108a6b059440f4b76e21216065600c12c2704012251700884216a042051363ad6eccd8a5416096006042af03093e07ec4804090c84488a083c213110f2450b268060012b43d1e006d32974ca29158140ca1c14351c00c00980740a941801810038a30430a408ad941a8d2086e09352830868001be7092bfbe8569143885c48180247e21a00ace702782ab718993c8d514e1a1022d2d03808d875fc09060a724a83c54c0492cca5455896554b0253466066097d8983221ed5a81c22c0284c701a92218610f68b0ad8eea21f01058e70102af088b876c603c27232018d4905c0e2e50ca90eb449aa07625876a703429c2610cd23f34b3251284f0eb243202b8a381440445d0c7d9008880014c9d8343d1470822304c0a0a09248269b50a66e1dcd3380d5101c4d0d6aa3e04e135ad91c03070811960241c0a10279b08c8b34d1758f1206740a501a6883853430e2441b05509c0c71001c21c100248320f01063ca0c4f3154703ac40c735095101f84e81cd483579e0a019800928c50022776e04e71284b586029f8561690001cd4aee9b2b24142472e1811522f024a21580e3005904ba2900bb169aa091811ad1376a8176d5606118180180123c18878740ac0d3238159020ec7130d386802812154c0aa4c40694089c04a65e01915462a36708010719614a234c5048d1b25289901104367c805fb923217d2755c28ecffa80c2c3751a0621843c88e0a55f48f0822665ee05382084a4d101250bed200cb1336e3ba00e30883b38b85d7461cab948e48ec54628a9e01c4757c2aa095a84740a4e8761633c14002c059b108701260c5348842e5cea12c195f0aa447118878484ad2220ae6139241f66c12ab34cde73a9d04294881c3ec31a0030c7b1d2dca0a4718400c0312e4f025c581612138450c1a304a5e3e4278394f8b22021b57484d0494834534d5061584407c445069a38675b0d5db23c4a39593dd900c273225c40d18c0e3427aa816182218ff58a7fb39d01a741002cc8c803d80b4001428062038b91a4b884c405c8bfc39092eee8a03359e88e3543ea650033132386cb4b43389860451b2116468838356332a2654425dc0882ada0619642a18f2aa55ba0515e428cf0c84731ca96019724fea39412e202a5205910c56aaa6af5c8062c680064399440547703dc401db704cd29b03d0050423ca92f9001692101f3b82d0a048ef03449471db60160837b9f4887011b41537a26ab1c602c5268316e20e0a24c8ac0ca1f9d4c8442d28fef38869181405d23be701a04091159da16514de2fab1fc08000850f7789a0c15bc4f9a1c01c1ae11718440cacca02e342d0895d45776f0033a863a075605d73070935004f22040714541a7cce9a5041a9912cc4bc56820247ce38196ee35f13 : Nat)

theorem tree_10_01_zero : tree_10_01.getBit 0 = true := by decide +kernel
theorem tree_10_01_cov : allCoverEven tree_10_01 10 10099 5045 0 = true := by decide +kernel

def tree_10_02 : Residues := (0x81e6089e6b33ad122e261868308932481e45632093b62e824156eb3113020d0d03ce070010b201183b164e60736100733b14400880c1a4d1405c0f39390c2b1f40c961ce258d034009e4612da86402f5106a220a4468eac930846fe0821a0529268a3a802e9435f1bcac02e5142788a0304b94024d383a4a4812473a06474c5038f4a4995e40023306bd6dd8f4608a5b07a960414240cc787622bda54e2060e4d60932e9089d05499b8580ab480e2098266e25e20139e81e79050710e2a10364b5600c1256668b0df396b6fd7a0430136251a0d4c3062e808514a3617b764ae45383851bc11910b55800c68b3390453d63c51bdd1a8018cc6c820e24433e9a2358d0a4a688816c2d45cad32875b690a204c128cbcdc012019f000804a1268c485b800b31f512c241ca5a25044e268235198aabc0446d617a008f43a2b464045020cdd504b6a624234627648062461b02ac024d808eac16b82783422291b71d81301825d052034a53533339672c2aad50eb8792bd523080245bf2c41857c086e1e40de7c92e8db8a2f0aad94f3cd71e0f02604a3c130020372cfc254882c2e14146270520a5636140e04507ad671834d340a1695ecc4d660566200f383e230804829726821891c4aae50193785b0b06ca89ec83e26ace892472528f0da4f93d48c0a91ec6018f0c24ca6010e4741a8062462fc81c4c005644d62498d1a67c1fc0c4421c08ab5f01205f0440203ecc76dd8863223a1b48a202848296cfbca7700c300009a16f14d026e05902cd806a81bc92106a50a03053097805441f46d3030969112819164305d01bd4c6d8f1a86e6ceac050209d16be832466ec4e15d2ef4a1e744298c80650dcf0b400962e012126a4124da5ac1865ef7ec70fe162026994834e394d9389b09082a02b83115448c44b068081ccfa43668b3b2d0b8804192ba88c89242952e8070104004108032d02fa9561840006410d74a781031ef2b9a40ba03801f661c38c67b4960278c8037a447659b00532c264a510b0082d0212004075a8c0b124d80600bf046c30101b6023c141e45d88491cc3c088e8284d28898a2630bc346c3da022103d308b622b32841752186eb2e02aa8006ca940b1959e9b03c8120d1b60a00942b1bee6894025608bb18dcf340d39f5291060e2718291868af288bf9660021e268a104880813152c348e131c869ceb0017bc2c89a9d94bceacc9311381a03c351b43a979464a4c0a8c7520811004072f09a181046559444650030aa1868e60c30ea006633183020cc089095a23d48012b4ab82ae032143997cfcd2c77e400080ae581a448591618070a559a632c64809a1026025f700cba2992535b40041966b209c01c20018199fb958e413a31910c142020681230a57094707240c015c0344184931aa966cc48802e4925923149a21ee6430ab1b580208dade29141b431c505b940cf523440624200223c308040b282c043604014e806a5405f751545afedc25cb28b1b99d39888d09c4028868310702c28d4381a3a076e3ff6416559598581045640714d10e4251240751f184ba0c740a52500693aa1e72241c05e2f54f26010182028c1829c352aad8a8d8513c311801943033c13278831823a6d109442f0ae8020a51200380ea5892536e26a7606013c0362a630032ac20642c41f2c310100230ff10c9e2b22800240c421024824751c38031ee242474b269a5cc55411501505333ab708984290ce98d46763e47b3971a6119e84ba0242708bf210130c330829e89 : Nat)

theorem tree_10_02_zero : tree_10_02.getBit 0 = true := by decide +kernel
theorem tree_10_02_cov : allCoverEven tree_10_02 10 10093 5042 0 = true := by decide +kernel

def tree_10_03 : Residues := (0x2575d324ae5672f32664620221142a0f5e3502c243b314006845f1046029094a9084a100145128cbe6a8cb01c538a6311230001a164c3c26090330a83e65a4046b6046b966fa91297402e54859423c44c619d600071c86972c22776180210a0508726dcc8d905d03f853a54fdc4d52a01922a6165321344c425dc78d2283202447816b0063c64801a9e8d12d631b58a0c43c0c4a05b2209e287098785e52d00980926d671c960c9600b812464c384515f804a320258c92b061820481c28a4c1850369152a1d1a8c18284ad88a0e5223f744488390891138a24ce292b0dc39642a2ac45386980240f87460080e88ace619970911d00688433c43a899fb5801160e0555301303ccdc1e9a31ac71a63c0aa0269191f0034c12840a5809d036535db1a2c851f081710c05101e6c52676f5c051f12a24e4caa9c40c0f0a052742a646250d161d0a042081c890d2f7541c005205bbdc2263960165a8e4a1497a519463318b38208bfc9be80237e1813049ba3917800e151c204b109c6668411ef02360343070f3148061609420801986412183023c98474061e902c0d61beae8aa40200943c43d3c9ae0159041ce7c32472260e6ab40fd8a430c6d3d87303c8d903302604e1804074e1d4f01161b18006681e928d73943145cc28fc4d62060948be4c4f800590bc0828a57c1128a49054228421130c98341493d091e85110a49811b55e64907bba044007748c979b068308990a910a8960334c06205966f0102104000e203c0b656ea5130f75ad3458461c2c5b0c899a32509aecf97c3cd5450c1e861038d6050582fd462f500203d05135215e9dc8d057a9f34042948ca23ec0a448d03e3540a5a181f2aa44cb4cc30edb4cb8afc0acad0c14843cb83b3d7cc43ac2c4239a52cd465224113526be37d8595e48004021f9b109bff1a83074ca828e70314b53c0cc00010baec4519e49aab248c311561865a0241662230712e1a2c48d76bc1040491353d2a4000c37018ab0146126814985a92b59110a0c20001502787f4e854848692a8629361068621b1005629a1ee60a583892a09e80136033c0198b8a803b109a40b4810b10a001689308d4e299e748c87eafb15e7b961903182ad1992e67d00480534a6bda2f293e2b4c109d0dda3891e7580e022f859bec940c00a672ac088008cf583606963fc9d58bc1744c0242196b488a011608f3c331a8473194130a770188b4f12a4a98dd625091ca809982f61075e08831371ccc68a721a2b09b4d8b403c42baa9116529caeab41c0df3ad68002686406d874ea2e52bc44a32cdc090a032c096224f20484202005610aa8f431d09b24324b33ad612aa6872080d6b7dcd449ca042900b2c1f31d17ad15d706c008c24a44a30d0f99050a47a2606c8139264728044002803414c8d70d6a52420884001650c6d61c0900889011100932be26008e2277966001bbca07d234c9a9b719850774a0c2184422a213783444682c0c604202511e5be808a42764930486ca5fa0299ea58c29840451b091bb7ac1224901a3939d6142e0943c4582398cc036d2184512646305223f816128bac57781d84511365244b84cdeae4e00806398b706a242920a621b7010e3098340efec04afd2cc5e4210168aa729d181a08c40050c0c2096a481508566111128cd164d085899e4970e907288e392a23e6f0f4bb1cd21087030732a215dda8100064b10bb2c0066681a79a8100292ad5861694a71030f48b5304f4612051b290119832ce9f4f8812522a5 : Nat)

theorem tree_10_03_zero : tree_10_03.getBit 0 = true := by decide +kernel
theorem tree_10_03_cov : allCoverEven tree_10_03 10 10079 5035 0 = true := by decide +kernel

def tree_10_04 : Residues := (0x1114e74f0a8c0c9840c4868211f304889009d919082ba884992488ef00501a7443f0fc61b7e0e2a7d9200515c456511d4430814ae232e20cbe0e9eb0f2e833c848490a1814809a3c92b435a94c5135a4068299c52620c0994da780a4019145456208cbfa3a4b011a9298c1d1595f880d23e26217c093e51b0254ab0a0c22ab4f83840c3a2a2202f87d01589242264219b0fa1bf688cc44360902c9df20ae201a229d82c70c084c452c8da8d176f807515c00322486163678ec70f61760880d489ae4861b02624892a8916e12ec55f4708c84101a6b830f1c86c89840c8d2b35a70fc1a682192e282c5b7e0138065b211007214494159020806eb401406af023806f808210000fa183e904acfb140bc1210a6965f140550200aa328a7601636d13429d31124a2522d866345d8110c9e7d27219624258c869aec00207de52924086031408b0f41980093344ac3115cde03d5d3486e60900e39165006a54202ec88d4ed458411056a5a797d1c47c08d9da3462f38d44aaad917d111f545d44687983a829447264159ba231ef892f566a818805a0ccd11c18a0e82c844405ce0d260226e4427f3d32f57078c2d0aa083bc11105a0c6630410041103c14312d2a08643604e09364a46b8807003f4d405cc045486726169b1575c0a95e2114d132a13bedbb08b314c0215843b7a4affd06bdc05c13295819ae8293041c002252356518cac0900c325bee2e904a0afe6892869b45811098185c3e5c00c484eaf509b6a158594288640100e8c0143220e7544430059a920595ca05401459a200227c0800343103a68a80a188b02a109c427148041d6300ca021114900f455ea62055c566428a1669d718529284124d81783e15020206c2aa32687e338d0808d8b41144c2701e816a12a159900e41820e00b7cb475ae7082c1a5892674105d74102357c3ad2a0002645604e3d893e49004b7439c501534b9290900d39c5324ea208ce3fb1af904420e4d635db3b4d214552a33a6321d4cd7101d124fb94a325c320e8ea9a64ae861064108744890519a63dd6a03a4a148cec0fa45194d53d52293f04136b08086b84ca62443f52309972e002d7baaa52025437650e048396f8b220856ba248192283c42580f62603a4d64ef3f9b68684775080e1202501215f581827d54f25c0800a343088ba2dac7006280e2404a0e1160e614251c248561050d059fa112e8bac5298809c85516917177cbcbd4c8b999c100153a2676006fc730aec4586c04a42580077e4970a8a004a6c994852ca164005c91de6594b3819f5498c65407c3d402b8e3b58180ee150d48dfa80201158011f46d01c131dc22427c6c0600403c990406c48b3ff88a89209d25a920687903c008b3ec6d0900461d2690603fd209abeb1db0ad629160274b83b8e31c97cbd37871fc272434101103885cdb5074640092d9d082a531c6d76c38426081154532002838a03101d67c0798b612e4c88adc0482034db0901106194f23474c48458d4f0420848623c1608607110a180c6d80ca933638e0c205d982132a4407e61d4d1443925e7778621c31a9e9c3a7790130a69d330b28508743ecc28886a8c606208a9fb7b39802284059631343e30066b2a2151eea0589a3b89d96981884c05d0d0322131006fe0b18c9062a804a703948f3bdc833aaa33473689c00d8d113f29b48009a240f0cb13b10044946522614bc7082460c02df20951ee8240b70343688481063ba824ed4e6b3b451125f48562c0810c0c0089826021f355d : Nat)

theorem tree_10_04_zero : tree_10_04.getBit 0 = true := by decide +kernel
theorem tree_10_04_cov : allCoverEven tree_10_04 10 10091 5041 0 = true := by decide +kernel

def tree_10_05 : Residues := (0x119a132802e3c0e8b6196a0e7ea4afb027e52afc4ad1e20d4062182c5a05931304402328285c02a4788380e417122944c800ba05cab58ae01428214a92b4c4d0c0b0c445f007b4d1c05cea82672a0e1817105c94b806200ad83221acc6134ed5d97c2017ca807bae7060080949802176ae4e0948ac3067c7a541eaaf3606ad1216c2dc2a98e1864692040824ad4b59701004979189908e02591f804e04062340e5d889d8911965b8b0ea02017c04f4ac80b60104d93322615005c4a04783769740ab2dba8b50750aa42d4091015041100942accc109b18f8024b6af576c0904e37a48c74004d5eb1052ad653483ca2874405199a91a19d85dd90163d53c5984c5a7012a97f5b7225295cd8b4094b672b32a08a096061b6be7c22ebc908040cd804962d93211c24a8b1a784b73928a08413a0a009d6e9ade39c3ec2a18f3a3300a980544d8c23a8b096a11105f250e2b654a8a7adb22384095617b599c459c4db0b1d30759956837293a1130f82cb9144a207452c6605ca050d5231d18929b0102e082bfa24103f77851e48d31381308b05a29d20d01d848c879dc5490808587163460fe24533179651206be2f5009db4014a9365150c9ad411406c09a300e8a06081a84e4e55290343790a7919680071c843ba2f563d0192aa463d510cdd3412900abd0002e217858002aa6060431253716f6d125b19ab62440a42b49cca0d91be109a5a60c0709840369325c89401500a9ad741e1144ec1997e0be81014c624c0926b13c42244a2a80439189da142e5fe2cda670484a600bb908cbb8c97b232372a9002bb0335132601681131177669526c8102ad14cc092006a0a94664c2a1ec4240a40bf610c058316900f0d8e921098501707e8e9206809c2264a9a0255f8844808d7051560e8777f594ccf9c373a041d90226836250098d053b6ac030e8f0852ad31bd704451131c630362d66917516a7087614c6c0a9441b08b4f31444290c405dca1406ada4e8e98f50651646200a0d62190a0002c903041453238e81a0d8c4a92f9442910ac20b8af49c1b57b626a346088c0c00604072ccc7830ab814c17d8b080f544dadd2514003041ca4d58828bf2a00cce9683b7c023002d908c2610e00c4e69d091791d790d0d4a7307402d0208084473e384c84b4714864405697b5003cbc102a552016c024a6b13f1e108686a392c1680422acd2d2099210f1a80ad7bcc4a108856133406d08c34a50c52f446a49401204c93482a0a33d8000813935c404d98e8c100a920e385740804c1d100a112150a019632142ba8c90791509c262e0a6f2243f194d78c580a1ea64552e6e025269188af015556613496d800fd738000929608992044a821025da4c0808432a2105ce47016222e091a1090fd0a20000068b1addf32403008882220227234802b6212539daaa5b89944151ab4a0e2252cd84b8185c0888a700f7fa73268664c3f95b40007f109a434780d056801ac3840d7a10cc44b2a9711384410009026363d2043449579c90b502e37354c15522005081ec9c4c1449200a3c39141061a04e4d2440a3e82b11b0c0812506617a1d01e7f2200eaa879acc2dd346b0084d6eb44e8611837b9c7aa85509445ec6c80a03a2441a4801404e2c22338c1460590d42ca101e2a1a8c433bc9c4d18e0449a2311ea2188066980500a9446783fac00d0c0515402b0c15207700f9e5014c5c900530a6000ab91e86ab87d8d310a05bd312c204c08d6a90008ccefa66194054c01ab3ded21d : Nat)

theorem tree_10_05_zero : tree_10_05.getBit 0 = true := by decide +kernel
theorem tree_10_05_cov : allCoverEven tree_10_05 10 10061 5026 0 = true := by decide +kernel

def tree_10_06 : Residues := (0x41a8291e80244908ade11d04989d70b81d10d69ff046d2092881320d5eb1709365071059a459cb106502d135a6d0d24750332643cd595c4a6d90801c6503848e0850bd69c7a028502629813482665a0662565b99da10c7e00204c053112090523988cacb2262b4d710aa26ccc78066201570cf765980934651c0485e3414022058123512d16d02aea288ead031481764855934b305009859b1199e3a1508c1e1ecaeec8f372462805900240950408a3482d53025bada4e0048421037d822c031073b74032d92c10c22d6c2d81fb74081a1698010c4e00257418c0d0a48401d2374c02c106d204c5402cc9219234c9d529892b2a411816ca716842ae11310a601a40e67c487996084083544300e6190e4c245aab0ca8833826d19d08a27d3c4008e950006b8364604d12c58908698ce54061ba52904e1c0189e2c79ca8387be885f77c356529e21b02906b5f0fda8f83d053106252922c04006b563681b40041b0093c58d4c424e8a3adce5462328c015037029cf15009871951d428cc41c3e08c7220f987361f0236280b2d8140b4784038ae02e32f1a01895d60721b71f11e6aa4440348f00410802104f7012b1461184425379690080036e27e840581403803da045781e8ad96fc41a4580620c5930a7e04f841050a4561e1929233ca31d980583801b24df78e68d02502a119dc3e03c6828e802143906e8e4db044102a636620a047102260e7292de18580a884a91e45162692425f8b9e58283587040612f50041d14d22a30e214b73d31e930b528a0140c40a44425dd7131b0550d0c963d8f8baa6a22488ac2c053601080d2174815031448998776f656394fe6234184fbdc3808c88881aa925d934154c1e5419003c2e8a84a421237de4474868d626002880d0a1ac0520c1019020aea0c6288810aa04b01008b950db6d68e44001d8438352c68ea32bfb6e1560db11d06c00ed129621e9717d9e29593b10cd991412698d9c954da640061010009634ac3a079110a11950821120c4b8a08aa2454ab29a8891c47f06c038514d905824a200c96262664169c79958e08646014c82970660a914c734a8f107678e3aa21124774776a8c66211ce6c542202c65075513116a9410a3ff83e7b96eef510054542b203803410434e075061280ae2ce05101e501014d27080421e940dfc065a8324643908d270808001c134a702752b31250191542d0106e0c62f94c06a180962c0f188c9aff822106f9408268041ccf9873005250b52d4cc1ac2b004d2c0e0b5eb10aa5570266469c2784d2113a13a126c706163cd70a891284125c178cc4d256d4393144523270a2952580088185eaac0ac43c7800a167152c259eb1061b590a5230f424770f12c85874f01c2d59b12502a4140c1030ff0086402ed7050008102882696ad4531c01de29347786e111498c00399021b2049d5314f86d610264078058bc5c8f24902dec184920874c322c98a25ad17dc6ff021a294f14b0738d41286091a0c0c26df23325c209484808a1141c9123c2289c4529f989602330773af1113518a18f80d2888c1600ef814d3b9065a1843a1c0881aa2014d6001b60b3f5440079c400067aa4424528edca0b3acd7582b008c7c0b086121523431ca3ca5501b0c48bd91ae32ce4a8a4312b1208a410062700ce1e01172163801e60631acf98386708e6b12b9d2b1107485050a8964b584604ca18942590e2613fc4600de0edc80a06059a94d60c8b8166e1822cb5716030ab603e848a4ddc2b1b826432960604bc623c1c29018151ac02a01849585a358689c109e820daa4dbdceeb4083e3b0a0b7181edc08328a81e8ff806040c35830bc5a4127aaa64f98d0007a033189aa003b5 : Nat)

theorem tree_10_06_zero : tree_10_06.getBit 0 = true := by decide +kernel
theorem tree_10_06_cov : allCoverEven tree_10_06 10 10631 5311 0 = true := by decide +kernel

def tree_10_07 : Residues := (0x1181374f9e47126521185ed0a05412a83829142c9254d0423390488a740b1961406ab1e9c992c55c481f429510cb40613f0333568eefb46626d10f34c1a4d11000ba400810c40c84f1b8d071e82170db81799090ee8c4440815a49b3f8e1e218032090c0028e88db29021697085c08980843111d64c23fb44a82c129171101c91888830c31dcb0a040c39f2080cca58614e03887500f90b5a1722c2852f8df9ac9c10600729d3d4b81c0a327d0b057903062d206b92272592e470140444ab0e8840843a3f0cb9864d600a013d00308d8e4405daf47c04007880ea13762ca267f28080ca5e120504d03007a20984f8b91d2490fd2c6c24baa2454202b242930fde08124394cca34531dbe04fd3c6d40197442d2978fc0c912c4935d21b6a8603e620c8999e91843608171c54e48c08b336ea80a14d8094a3709160aeac9352814984d54018172ab40527e88a451fc9431548a4a18a3ab22b518a130a14a2614e2123369031dd546cf5d10e4085523c2313304097053a1258c84b2b57602038c0c8ea6eedf20206e23c103f9602e40a60a432a218442508a319a91239a0c171a42f0292d6d623d7b87d294a0a8ae6d60a193e8c9d10880e234a4808003902980d318a2c39c6102d550400587db663d25102c66c343066ba98d0c092488c73229ed78a80814832820430c15036b2f90bfa6a968465c3825a00208cc6904b09323024c80b15564503712515b602801898030b03c5122d2a800c074db10cb6a4b31102190914c2284f291c408985574893626603765619f288b170303362dc6105fe620095657d000010a7606060f866a0c281b8338240240024bd5a62454f4a11e0831eaa681096f6419055e5b621c73b6804934c459d94091841f50810b2c8880a090c0b9773b299a0408710aa0140126c709b1b01a040150b27403a14e2c5acc80534a0b033d7c4808c080046424a7778c4176cb880f824960411a830a24d50d376a933a67e37962b82c3310d13d44818840409dbcea5b8142d4ec87498a8d06645e629d4f67050427474c4418848a7484e8e6b1c288018de84c2ecd91984417641d7871ebd04700c0231c0f0f1ebdac9172c35725045fba108309d3e104db1a7c2f718e784c682cc1015454d20934430c48080d80e26453453e590239cc5203c142cb5324a021410bc9794045a83486a7c3487a58cc8854983ecc1aed5fb42d34960fb405002e0f310801f9d530a74b50b60976a6806d208245d6d2e5311ec4067bb4861385467ff54b964968d6c5420e424281a63854d88d40c02a1c153590d04b1bf27d3942860e0427a44c47d2225e1998f20034680864c038e2b036e178e2ce01d93a419706b2fa05409890c917f8e0f5da9d185ace256a88584ddf7a881daf5d19a040d0475d17df6024b836178f192e841402232460b0ae52308101010002a048e35022188d008dc80400601922c1b722804103909cf05a0cb58e620a086d15069973d11168207f2c32a401c100e18f866065c04de4006b426b0b565440ace40032064833a1f8039260e12900d8a0c02b2e0527d12234ec716810149e1e57086016a741ebc6a2221c9574a51e023601070747bcb78141d5c23a53305b29916e21f5210a910f035c00e6b7e31c811418c4b4c0208b0439bb851085cb6961397101052806c2fe61cdddcb994c5e323611102180804660b838bcf1920a046b0984208d96516a160b2a292178d22dc0d00264001283546a8247008bd6c00e8530100d5 : Nat)

theorem tree_10_07_zero : tree_10_07.getBit 0 = true := by decide +kernel
theorem tree_10_07_cov : allCoverEven tree_10_07 10 10009 5000 0 = true := by decide +kernel

def checks_10 : List (ℕ × Residues) :=
  [(10037, tree_10_00), (10099, tree_10_01), (10093, tree_10_02), (10079, tree_10_03), (10091, tree_10_04), (10061, tree_10_05), (10631, tree_10_06), (10009, tree_10_07)]

theorem pass_10_ok : filterTreePassMulti 111393584033116634467054334019869 checks_10 9999 2 1 [] = [10, 11] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

def tree_13_00 : Residues := (0x15fc5d2aaef334bf44badd1d8efab0db59f7cdc3c7c51ad0eafad7361ffa6fccd0f7e1acc2d75b99eda2abc66fcfbdd4a7ad51ebe38e7deff39f7d5af75dd4ba178de19883cdbfb7f39eb6f2dbfcc777bbe5fb933dbddf1337cd4d18ad6cd7e237fcb3907e7f2756ad67ad38fdc2f97b6037c75ee75f5adfbef1eff92cf70f1b3c2bd7e6c33f7e7e9fad5ee4ca6face33e6d59f6b48e788577ecbffbbdf543c8dec0bf3e6de3cfd07f64d6f4a8ebcf6ef94b779776e58bffd73a4a36cbbf4f6ffb7cfb3d5ebaf37a0ed9a0abd8bfb5f4edc553f9dba567d69a8acfb73b4ee6661efbfd903eefbbffc5cc3fffab4fad2efafeef4cd754c4ab6f7ebf72d9b3bab9ff0a36ae73f5eb31fcf2dd77bc2b5d837bd19c76876febfb76b0731fbbb0e5ede8fff5bf77bf2da75397f72c5b77e3fbcd57bd905bf3ed93af3add196ce62bfc7a7e4a7f7c85d26b9ffbfef5c9acebedd875b645eace4f6311cab1ff7b4fe53757dea39a5f6643fb7271cfdf5ee72195dfad50f489b6f9fffcbdfbfaf7fac4bf5727fbf6cd94a9e9f726d9ecedfaabfa6d51cfba3ffbb1bedde8a337cf5bb7dbd5fe3beaae1bbbeffd817faef87a7730af45a3dfbc65f50bbad7f85d774f37dbf89dedab3dfb5f9beec5eb7b5c685778b6f4fa97bc5b205e5a3ea3bffbd7f9ffeb6b70f59cd54e73aa97fef4b8a0cf297d99f4baa875fabfafefbffffee9d41ba9c5691e5782528b73f30ed87f93a579fbfbf646badfde25dced5f46dbe99b2ee32f3093ee759f1de2de6ba39dbfbd34eebbee1dbbe9fddbf6842d3793d8169c96fc70d55be08d7bfdf0d5aed0176f369ebbf44ec5eb55debbec3e7ffd735f49df4bcf0f7b78af461d6dcdc75e8dae57c87ffdb7eee5a777edbffe13ea75b17ae3b3b6b862f51edef0f3d2fb92facebffe7c37dd7baad7a3722fdd796cf6e80b75ab0fbfdeb107daab0e3f6939681bc9ecb4216fdbbf97ddb877dd772cbdfdb9c5d67b47b8f9ae77c90cf4c774d997db62fab73ba47bfb5d626fdfdf9ea5c9fe1b70cfced14a41ea7896a395d82b977ffffdf7f5fd5fae155d2f99be94f3051d2f7fe955ce72ab39af0ed6d7ff9febdffdc57c5a7a04da3de95f2f6d1eea163aded7a377d9fadfbcd5b7b91fdbecf2eeba1feb5dd0afa63dfbc5a2f50cee5e1f75fe81bff7ddd87557dc7fabdbeddaf3ecc517bb7d8ddffc5df38ab65fd55fb7379b64ef979529b36fdfe4eafd235fef5fdfbd3fff9f6d912f0ab5fba984e77afbf38e4edfc266fa59c57beaeca7f2deff8d5388c6f27357a26dae1bb7d73593af7fdff9d64ba13efe527e5e3fd4673698bb5cf5c9b7cfda09bdeab3dfc7eeda34efe9cae5b4fdeefdafff17b7a70dddf8ce0d6edfd7f6e16e398bdec1bad43deebb4f3f8cd7afce756c50ff9d5dcd9b4efd7ef6d5232aeb32f77f5f74b5f2d5fffc33a3ffddf77c09bfdf78666772dcedf351596be6a5db9fcaa3b72fadfd1bd5059b705ecf5d7abcdf3edff6f2fdd36c525cebffd1a76ee9eed29f76f3d7152f6b26fe0bf3c7b67cfd037b13c2afbddffd37eea11e712d6f9ab67cc735f653277ab5f97e7efcc367ebd43cd8f0ef349ff78f7dfb5afae77ae3ec06de9f43bf1cb5e6b56ae4fe7e09cd3fec47eb36b518b2b3ecc8fbbdbcc9dfa7ddeee33fdb4f6d79cfedfdb3c11987b1e85d2bbaef5abef9cff7be71c7d78ab5e52bbdf3f663d545b799daeb433587ef0b33f65ff86ceb5f570b58a3e3c3b3ef9adb0d5f71b8bb5d22fd2ccf7554ba3fa9 : Nat)

theorem tree_13_00_zero : tree_13_00.getBit 0 = true := by decide +kernel
theorem tree_13_00_cov : allCoverOdd tree_13_00 13 10079 5034 0 = true := by decide +kernel

def tree_13_01 : Residues := (0x1bde411622fe2ebf498b596673d79762d35dfb2ef51d775f6b729f6748c185f3a7bff687af37dcee7f7fcd7d3acf5bf72b36f5f60b6fc7f76cf3d47e4fdef61f8e7b3f5fd6f06c4f91fd7fd9f79db47cafd6bbbcda76df783827077a21f7a6be1efad7f3ff95cfdf5fc3b76975f4c7f4cfab757ff53eeacbf9a56a7506afebf7513b1f467dbebe4f3e58df7940bd91353fd6957a7d6ff5a37237d9d6687c335fffb9e9f0abfedb993bf7ff99a7579de757c1bdad6488ba9ebb9a91e79237f6beabdb3dbfaff5b2fcba86cfdab26dc0b8559a3fdfffff25cf1f88ef7ba4da6ddabf67b565e4e27aa7bef77784fbbfab2dafc68877ecfd7bfcfd64dfd6fef13f3dbbfdff7f62a6cdbafc7ffb99f5ef7ff8951bf38ad66ed5e7f7f7b515f4995eebff2ec726175d3c44cff63bceefde7af7f5eecb517665cbddd7ecffffeaedf7e56da81e36b90d397ad7f1feaaef09c3fcb4f9e5b74cd2eeadf36fdb9e75ff6cc0f5c6fe5ac33beb6e784d69c7a1d812db5bf45d2e8f51dfbb7e8b7de5768e7a675dd69957ca5b3f5ecc46a9579557bf36d5eefd96552f39ceee9e685fb744d2c7e6f1cd3dfe2dc6136aaea65ed0ed6ea37bf7ebf3ed77edf6875b91c8dde579ef3fbfbf279324f73d0f62dbffee35379776767fd1ed5676c65d8c9cbadd7fc4edbd6fd03bf5e453b48de420eee4aadff1be82b7aca7ff4576bdbf711778d1a2b379ee7be7c04bf4cb80fbdeeb9cccfde80eff7e4b67dbe4a52ebbbdd9ed9233f3b75d4bdfbb6d1edfdd6338fda737f6a4fc5e0d0fefff7fd576fe3277aca6f79dbd7fe2235f92f177f49f578abf56c27633947ccce9d6127ffefe9fabc6b20eb47ffdb3def7b5cfd39cf0db368a36fffbf6ad7eeddfad5bf7ffdb145b36c3ce72fceb7bdef36fff8b5c1358f57e5fdfff921ae5cccf8a731b90dabf547abe4bfba3d27eb111ffaf6e7bd94d7b931fdbaaffbffdfc2c1e8fc95bfb396fc731aefede2db77ef4aebb73f3126de6ef775d2949f6f9b49fbfdc05efccce75def7c074cbf480f9f79de7b35162c7ba23bf6f5ba8bff94d7b505f63fed549ddc109ec4b7289ebf702fdaf6dc8ffaed74e4c6e98db9aade2ff9b9bba7b2b1dfff6d1bc2f3bc932793f7f7f3de7a9eec4e276b85bedfbadf3f5fbf7b15dadc2de995d55b218ed1fef2ce3d9f8d2c8bb7e859e5ddce73d2a9a6fddeadb3f7aaa7aa5588cdebf3694faa65aeeb9979c5ba9efb45fb77ee2bc5d2e8bf6b6d206e178e5ac879db5f730d69fd8ebc0cdbfeb9e76fdb3ed5dd2ccbb69e7cb4ff0e43dd55fe3fad7a72c275b1e056da9fbedd5ffffcdfaeef4e99ba2b4ddebfbd79efddcf71bfcc88f2eba1938dd3ff5dea64bea2b7bfbf9eadd9ad473f62a47ffbdebe677ff8fd76cd951bfbfeff76f3f23dfdafec9afcff7afcdfb8458fd6d357f77c87bbbdf795791c9e9ab79bf56ed96c977bdc47e3ce93ffffeff166a8740ed9356fcd8574fd36bfd7f6f36f55f5bfb1279e256775e574449ad6f60fab9ee7ab9667ffbf72676dff543e5e77ffeb30f859ae6fb13b16bfdaf97aa5aff2b226f40a7bec69f3c9f5f6f98be3722bbf5fd582b95a967f4d5df2bffabb57ccbf8cbeba5bb70febefcea7ff3fad7de1f597be117b8390707bedb96cf775afd4f8b6e7be6ffafe27c8d83dafebf379c7e1bdefc9f8af3cdbbf8fdb41bebdb353bf6bcd72facffbf9dcefb3d785bff7973e860c4b9be53b5bebbae2bdd37eeb2d1ba7af399a6b464bf5d1fd11a209ef7 : Nat)

theorem tree_13_01_zero : tree_13_01.getBit 0 = true := by decide +kernel
theorem tree_13_01_cov : allCoverOdd tree_13_01 13 10037 5013 0 = true := by decide +kernel

def tree_13_02 : Residues := (0x3f6ffcfeafb5cda9ada9dbfadfcc7bf2e9e5c6d3c6d3dd2c7df4b196fffaefc32bf3a3f802dcaff1bfe757d6758ba0bacfe1b430763ee7ded62e53ee65a3730dfb84b8ff52f6eebf452fd7b6fe72eb6f965fb4ffbf975f5e8fb1715dfd6eb7ff7ae7d9dbbf5efce359dbbaff76be64d6fb55bf21b0f43df6fb49a9f79f8fde7fb9999956d9f9fe7a19a1feaffb5840f5f9b7dbfd569f939aa5e7c97cd635e77f7bc824f6fe3db977557ee1f7e595fc83eb45beaeb378f264eecb73705f75bd4facfeb3a1070eef49fd07cdffde6680bf72febf715e3fefb77f9ff4ed99792f147547d9b3fcf72339cba71bbffe59f37d07cf5ca7159ddcbdf25c7858eddfff65e16eb02dd43dffbe1c3df30993622bb62f8c2349adffa61ef0ffbe8bbed9fed075eedd16fdfe2ddc3bbccdfe9beb9e46afc66f6e45bfff36d9e7df2781aab4ffc6e520bbedfde5f97777f1a4ff7fbdd848edaff1fe56ef5efe7fa9b6f71eef5feabebf7e09bf57fedf6fa53e579af41ee7e60c8affbfdf6eafedfc7f6da8656a4abb2f97ced0ff7afd3b32d1e66ff003b2619fffd85d8f648f18cc11a3f5afefcd97de4d29f6baf65e52675b5f11433bdef6dadda6487d4d3e0bd7bfbfc2ea5433fb8a37fbbe2d04efa2fa8fcbf7a5265743a3eeeea85ea9f5c6fac9e6bf1f6b66ffa9cf57e31f7d6eb1b91fb9a69ffefd6db7fd18cdf9c9796a144855735f95f8d444b9da8f54eeccd3ed9e773bb3f315f4f489eaee3bb7c94bdc77d887b05677f9affcbde47a17f8ac7a32fdade6c7f56cf7abc287e7fa20c67b76ebef2cd82eb5dfe2fddace609e7eb462dce978ef8557fe3edef7e19e6fba339a5effdd92bb5d94edbfbf4edf85249c9eddecf3f6699fe6ef1ee136c8778f767f9966fcf37bb793924a1fb72fdfdb729badd49bbff7a59cc5df67987ef7b7c7feaa1f71e973b462d7e7906735bbf47fbad741b34f7d76ede63045fe7e143d5ef36afe367b5bf4c5e351fe85e27bd3ff59fee6a0de11bee3bd293eddc7757912f2fa8cfcddcee79b7cb33772af15b9d222b1fa9faceaa1228569e939fb318bfedb6bf7ff9659df89d8d76bef8c7eaf395ff66d6f8fd67935f63af957a157777c5c2ea64a5efd3f15f45f720b47ddfec51dfcc2a5743fdfdebd07cb2be1265bb5b6f7bdcc288fadae64a7a6f5d6f94b27be9b3f7f5afc5883318f126f1ba1bfff9864dc00ff6678b4cdcbf5eff0b73e9f4dd5256a615b6fe3fb7f576fbfdff513067e7782f59ea7ca5f6fb7feafd907efd7d57faf778ef6d95fe7f7af76a7f8ff5b7121bbdfeff258feeee9fa7bfb7dd04a763ff2d5581e4fbe79b6cfffda276f663f56279d7d97fb33ddc3bb47fbf68bb77ae0b7f9b7dd17dff0f7865ffb592c431f46dd446c990cfbc387dffbc2bb40d7687a6fffbb71a1e3a4fbd3bb9a8e53af3e0becf9a7ffdd8e5d39cc4ef3fcd9be2ae28f49e99b72ff9feedf7fc7a8efd7f4efd01667bffb3e0bf92f770e085cd7f35f2bdaefa0eced377264f1ecd757da2d7c13fa9a7ef877eaaee9dbc7f6f2413defee7ac6b3e93e7a559c9f96abfdbed9faf021adff57f85985e7f9f9b6a99999dfe7bf1f9ef9592df6fbc2f0d84fdaadf6b267d6eff5ddb9ac73f7afddb9be75effed76bfba8e8df17afae9fdff2dfa69f6d74e7f6debf4a2fd776f4aff1d21dfb0cec5a677ca746b7be77c6e0c2d87f35d05d1ae6beae7fd8ff53b401fc5cfd4c3f75fff698d2fbe34bbcb63cb63a7974fde33fb5fdb95b595b3adf57f3ff6fd : Nat)

theorem tree_13_02_zero : tree_13_02.getBit 0 = true := by decide +kernel
theorem tree_13_02_cov : allCoverOdd tree_13_02 13 10091 5040 0 = true := by decide +kernel

def tree_13_03 : Residues := (0x17d8ee8f07ff981aeeabecc3ba678099f2861d7e66ff66b7fee5efbb7bfddba1cf1871f1f67b793be8f1d8ddfcdefbffefe55faf97dd3bbfbffb12d558593a4f17fe0716bf1a6a4a33c3efdb02f55afa3926fda72bedbee53b33b6faf1879c5bed71cd95f7b25fff9fe79563cd16cbec1b4ff7fc8ddce31df5b517a32fdd7ca72fd6bb94f6fb7e9f74ce3fb7f327da8ff5defebfdf95f433edb7235c7c57fb13eecd2fa6bf0cbcb4f5b257b2ca19a495fbf8bbffff937fc4dcbaef770f313dd3f76fdedebcf9e1aaa5bbd5bdbe8eb72cffb9d96e2fdd6955a9dd583bfd484d9feb197a3d8fe91bff8e2d3cf6c4d573f9ffbf59d616fa95e9ce007eabddcf7775dfff7fa6bc6efdd5e3ffbfddf635b5bf8efb3aafd3eabef8192f4645dd1e92977f3f76d57efcf3a76cee0e27d293989efef772dcb9dc960ffbaf7f1ad65bb5e77ecdc94fc5dfabbf7fe6ff7e4695f8b9fee3e46e1ccce68aaeabea3be9f77d3bfc3aace660f6f3517ceb76f39afeadafdaf73d7f66c9db6989ffba4fc777433fbeffd2ebfc6ff223872f0bfdce5357f4ef9fcb4f558e55fa6471b2dbd1eacf0b72f1ffae7a8d5150d4fad6d3fba8f7cb76becf71f8ebd7e3576f2f72ef8f976ea755dfee7feb1aeffdfc32dbf8fd3b0d5a9f5997ffaf973ee6951e57eb95fb532fd71f8ee588f792bb67fc61ccbf7ecbcee3f6afe90bff1d3e2c17f07934ed13eb7e1aa6659f3d35e61df7b4afee60c6bc346efffff9c4e45a7f34dabfd4fe4b97d9d98ebbece47f0c8597bede76fa297fa2e3bde7b8e4fb8e3ffefc0ffe6fb9e6dd3df95f7b32d4fd0a09592494ecf66bf619ad09c7e7dba5df14c5b277bef34cbbf01e6bfeedfe8e397da7effdbbdf99ae5bcf3a173cf69d667ef76ffdf96fa71c5feddff59e03f74cb3df7b9368ca3ee976f9f8e42d661bf59bcdca4926a4142fcad337bea7ef2ed9e77d9ffc0fdfff1c77c9c779ef71d17fa517db9edf7a684c3f89cdf75c66e6fa749fcaff56cb3f9689c8e7ffffdd8b0f58c19dfd4b7bee19eb2f3e6999561fb5f22dcb2783fa0d1f2e3ff425fd5bf1dcf4dfbf4ce18ff9b7527bc469dc7e3afd32b7ea75fa9e2a59df3a7d7ffa66be56ac372fc7f6d30feffdd635ff9dfeeab95dba7c7dd3bd3dbab1faf5c7e3bcdf5bb4fbc577f2dad7cac2a2ac579d7fe3d3b43cd5e2f6d3638997ea9c6abcb4fe7dcbfab29ceff43d387113fd8ff5d2ffdf7f30bbb8fc977fe465b6e4d9bfaf3bd6fd6d5fd673dbb5cfa2b3dbc199cd570ff72fbbe5f715f55d5459ccce1d89f1dfe747ea589fbfd9ffbf757ee8fca4ecdfb9eb769ad63fbd77fc1a4ee74ed3bbdfde467252f91c1dcdb973cfdfaadbbf3fba525e2ee898bd2607df55f2fd5737dc7f6b6b1beeff7ff1eaefdd8f597fbffeebbbbceef55f801ce5ea57da1ae6bf7fe7f3aac8dbcf2d1c7ff625fc6f17a635fe6c84aff706aee56aa5aefd1da6e77fcd3b5c5f6f6af7695561e7cf5edefdbbf2ef233c3bbdd74ec8ffb27ffff747f7ea496614d37a936bcb4f4c3f597d2cddf237fa8f8eb13b6df30bea7eff5fdeebfc56f933fb7f1ccbbe5fb7dbca775afd394faefd317a2b6bee31ceec4ffbfcb60df4da2cf1aa79fe7ffe937bea6ce3adf68e7863d7db733729df6df5396fd92717d6abd036fdf0f31495963f5a381ffa3c972686aad237ff7f772efa7d7ea9fdfff7decfeec6e3c5f727b79be3e3863ce176eff7b77de9dffb59bfd99fae1853e640799770cdf55dd6067ff83c5dc6fb : Nat)

theorem tree_13_03_zero : tree_13_03.getBit 0 = true := by decide +kernel
theorem tree_13_03_cov : allCoverOdd tree_13_03 13 10061 5025 0 = true := by decide +kernel

def tree_13_04 : Residues := (0x6431addef5194d330d9d92fb5b8b3cff663fbedf74bd6ee7a8abff783e35dd3d1ebb3fa79f13a35b3fdefbb4ab67f2be9dd57e637fbffe7fdbee0b0d5bb79fbe73cdedafb2fdbbb93f527eef03bf674f7db95b82de30b4fc3da7fba45d834fd7f4d4cea13ef75bbd0e1fc76c47ff6fbf3af8abf67f5c7f5c939ed1fed3aa2bdf0177bf3dc9cb7f7df01036bab09eef7257ff7bf7b33e8f92e0adefe45c31b57ebfbd7cc19092f9fc56cec2dbad7730714fd4fbd602d4bd647fda9347becfbfb8feb51c8d5d77f8f79da6278f8daa9fe11bad7fb5fffba4e28cbda9a3e7eb1d2f63c37b4a7637dfc8fe789fdfef96c578f7657f9e747697e0ff0f5fe4557daf2cd5d7da1a8aa16feccfdb4ca097698db8d3eb7dce6ec5be733f5f9dbebf5aeeb037f069c7f72ce8cb2def9dbefdf5fcfcd975f865ffebe757dfbbf295a7719ed7e54e9d77be7edb3f5feb6314f7fbfb49a4b9bf4fbabe73f264732f975debbe7d2f57f77177f1962507bbffeb71d77a7edc34e6a47855aa81955fa1f973dfde1c19e929f6bfe77f9dd8feddded5efe60d1c8dfd7bcf651ef9d7a0b999b1f5cb1b7ffcb7a4ffaf77f6ae4beec95927a80e793ff51d2bdeead85f5fdf5af369cbf781b77be6ebec5f7737dfbff1fedfb0c6ebbde2636bb678fe766ebb75d2dbfb2d4ffb7fdabdeddf6eaadf4287bdbb734a7fdbcbe326bdede1b57c95e65a62f3b63e83f939d7b75775ea3b5b4b61633b6ef9ade0bff77dbc2c7b3cdcdb6eaeb7755276fac44ddd6523dbf79df52cb7bfbaf4daffcdedb2729f3af2eb85c6bb587c244f3f6faec9b3de17de3ed7adbebb452176fcb7e873c97ef74eab7edcbe63bfc598e08bfef417da9ba741d5c81e5efbb7adfedb7fb5eddf7a7813ab82e5d95be82f7fd10719a3fdc67d3b7ed572ef7e93ce17ed3f6e84a2dd7db5eb7c7be87bcd9375f6fcf2243e1add63a1d74f5cf94e4db7b3ff5b2f5dfded34afb9efdbc4a6bbb2235f6e4aaeed7576db3b3cde343dbeeffd07b59f76dcc686d2dadc57aeeaedeb9c9fc17c6dcf465a67a93ead87b7bd64c7d3dbfe52ceddbde142fb5576fbb7bd5bfedff2b4dfdb4baedd766e7f1e6dd6c647bdd7630dfb7f8ffdfbeceefa37d767deed81efd396cf5afbfafa1b577bd4b8affc9e7015e49a9377d2756feef5ff25ed3ffed8d3af8d999d05eb9f78a6f3debfb138b067f7ab7bbb7f1bb9fee7fd6f949798387bfbce9f85faa98155aa1e25672c3b7e5eeb8ed7ffdde0a4698fee8eefeaf4be7dd7bae9f4ce264fce7d5df2fd9d2592dfdfef28c6d7fafcdb7e7deeb972a7eb798ee5a94fddfbeae7d7ffa61fae9b3f3fafbf7db9f7b4d31734efe3960fec0d775afd7db9fafcce7da37673bed7cb1db196e90532dbf337f68551585bebab34f5beaa27faf0ff07e96e2e79fea6ef1ea369f7fbf91e7f13fbec6e52dec3c6f4b8d7e7c595bd314725dfffadfeb5d887f955b1f1e465b9ef1feebab138ad7f1dfdf37de2c95bfe26bd2b406bdf2bf28e0ceeb5db43736a3f9f4909833ebdfd7ead8c3a27f7b50749f17ccdefdeffea4ef7790d5d6c080fbefed393bcfdee80fbd455cb7f8b79c93afe3afe6fd51f5cfdf6ffe236e3f870bddaef7c85732b2febf2c1ba25dfe5bc3f2d0c7b41da9dbef2e6fdc0f77e4afc9dddbf4df5b7b3ce7df9eddab0d077dbfe7ffdfec67eabb97d4fe6d52ddf7bfcdac5c8f9e5fcdd78bcbbac7c1effd515e776bd2efb7dfc66ff3cd1dadf49b9b0ccb298af7bb58c27 : Nat)

theorem tree_13_04_zero : tree_13_04.getBit 0 = true := by decide +kernel
theorem tree_13_04_cov : allCoverOdd tree_13_04 13 10039 5014 0 = true := by decide +kernel

def tree_13_05 : Residues := (0x27faedd347fffbae4ff3d67533b1189faee1fe015f31febc93f551b01d6b67f3ee1c33977bfffd80dc52d7ff6cf7ace347c5542de9b3ff7fd670537d7bbff95beb8a7b9cb7797edd5f97ac5e53dd7edd971f95f29edfee4a9effcb5dbe6a7fb939de0c8ef656bf86f661ead887b2f7f35151fdfe57dd05dde3fdfecdcf5becbd3ff933efdd68f7428df8db1be7f7dff9b4cefb27edba7d67e925267c6a767537f2548eef7ae83b7f7bfdab22f776be13dbc4bd1fcfa3ef89eda5febea2bfecaecfe7f6ddecd284f7d13b8deb3dadf7a7f1e85668bfff17567d723b36f250ff2fb5fd3e77d8efcd3da3ace506b8f7d3bf714667fbb9dd2fff6f74d99ef4be576d5b7be3be6373256a9b9b3d94398faf4bbeab157ff37749edbdf548c7875cfbb3d337dff65b98f7b66d25c8214f7f7f37f50bbb997d7a558ff7a38e6ef09fefd7fe6d7d7d7589be7a7eddde5519e7d7e06eeb9b4877f783dfffa8957e96ffeffff6ffcbff747c3bfb07b24bda91775febf5e59fd7d37e4ecfd396138de9dff25edfce89cfb6f11ffe37f6f9edfb3f7fbef71ae56be679ffdb8ecac5f12f668f8fcfe7fc831fd6bf277bd59f60cc2de93e6bfa53d35fbff9f968f73fd37efb45d2e4cbffe31f7589957676dfa1ff53f7706a0bb77b87e6c5afb5ec53ff9eb97310aa3ffad87fbddfcee1cc71fb77e6f8a9c0407c2fcbf37f78db7eb61f7f1f86ef1acbb1bf6467efebb6097797572f15bfedf9df9fc4bb9ffa2b79c15bbafa517c6beaf7661cdf929f7efdbacd76355d9fabdfeafecfa7b7d373432780719fee8bdbf7962bf5bf6db97bb973dbf9f737e1af4fed4b76b0cfdab41e67ce86f77d397ef72c9254f7a69e6a5670f653fef15d9c9bcce5f526bfdbfd64afa733d939ba8f7fca6f0e6a567965ef2a4934ef7e9cbeef6173e6782d5bf30d6ed2b7f2f587ecef9fdbce9dde9db6fdafd469efdbd177f98e01e4c2cecbede5f37f57fbd5f9baac6eb35dbf7ef949fb3866ef57d63e8a5f5dda839ed45ff9dd23f9fb9fb7fda8f4eae9ee906dd7f7e626fd8dd358f761f8fef86d7edb1efecfd3f43e0203951f67eedf8e338773fbbdfe1b5ffc5508ce9d79ffca37adf5a367e1deedd0560eefcaff85fb6e6ea991aef8c7ffd3274ba2df7ecbfcef169f9ffdfacbca5fd67c97b43306f9abdee4fd6bf8c13fe7f3f1f166f48fa35371dbff9e67d6a758ef7dfefcdfb79f6fec7ff88f6df39173fb7a4ffb97b1c869cbf3727ecbebf9a7afd7faee895bd24de0dfdc3e2effd3ff6ffff7ff697ea915fffbc1efee12d9d77607ebe798aa7bbb7e5e7d91aebebeb67febf7f90f7671c5eff1aa5ebe99ddd0afecfefef28413a4b66def19da6ffbeccbcddf3ae1e312afbdb792eecffea8d57dd2f5f19c29bcd9d956a4cec67dc7dedab6ea7d2f799b2ef6fff4bb9ddfe6628efdcbef1d60a735c5bcb3f71bee7cbfadf4ff0a4f6cdc4ebe6ae8fffd166a178fe5efb5bcd7b1dc8bef214b37bb6fe7f37537fd457d7fa5b791f7c5f3f8bd23dbc87d6eef44d5bfdefedc175ef7712a4fecae6e563e64a497e6be5db7e4df732d9ffbefe7d8db1fb142ef16bbf7cc9ffcbd37daf3b37fbfc7bba0bbea7fbf8a8acfef4de11b57866f61fd6a6f71307b9c9dfe567dbad3ff795277fb794fa9f8e9bb7ebbca7a35e9fabb7e9eed39de51d7da9ffddebeca0e6bfeffcd97b42aa3e2c735ef36ffeb4a3b01bfffdee9cc3877cfe6d6b80d8aafc93d7f8cfa807f8775f9188dccae6bcff275dfffe2cbb75fe5 : Nat)

theorem tree_13_05_zero : tree_13_05.getBit 0 = true := by decide +kernel
theorem tree_13_05_cov : allCoverOdd tree_13_05 13 10103 5046 0 = true := by decide +kernel

def tree_13_06 : Residues := (0x372c3859af1fa7f6b437eb7f7cfbde6ab2ff5fffffbd8efd6fb5efd16cd8afffdf8fe634ad70d8c678af3db3efd64b793e17bbae15ef7b8e2a7e9fb6f7bbf90c1a7fe9eff3fecfef59edadf26a55b9bbf64e77a311ce6dee7d708dd0be73d509e1cd79a777eef50dde2bbeb3fffb377d77b5f7fc3f87ece8477f5773d5eefff22f9a92b71cc77f3f52ae56f7bac5c27964dbcbfaf7ec3076fbe3d237d4ffa737bfadcdfce37fb73fec0bfd5370f0f84ffcfcfef5e7c4fdd635662cf7faa8bbecff957979075b27e56e7de8c5d7f9e77ee4a1b7ab2677771addcf96f7adfeba1feebfacd65f7cbb53bf3ff4fb92e645db37f873efc1bb77ddfdccbcfa7b55967f60facdb9a99d7b7c675921e7ab3f17d052d1ec1a9363bf23cd1bafbdf7eeae79bb09c7ef2b70f39d39d757dec1b6630b58df243e27e8dd66c3fbf20a7c69f77a9fc3e58fd9b953df3a779628fa54e6affff139bea1adf3fdff6aeeffd73f4cc2af9997f743ed6e77d6eb2915dbed7a4aff3fbffcf6de31ddc79bfce71a676a77f4a4f67e7f798eeaae3ff37da99961c37fcf921d567d37c5c9b6cb13de2356c5bcb6eebf56dbfbbe6bf7f983aefcddbfee825a965b0190f5fa6ad7837ba54ebee825cd5ba8d2df7bd21865d6aa715dffb79f7f2b37f4fecbebbba83edde8ead146f2bf43e4e75ec93e0ae3f6faffebe6cdae76f1cf1f2ee719553372dfadf4fc3f274eaffcb73aeabc83beb6fd18e1d7783bdd96efa99fbf777d9b577d55fbded8aff2bce24a5684db997596effd9dbdf9e6f57f7d9cef7f76c7bee2641fc3b72fd74bdfde5753ed97aafdb75ffb4734f7b4d29be5bdb7d5c39785bf5fa1f77e7fe5257dacb7db33d97fc62be52f8dced6666b73b1f4a7d463fe9bccdbed35bea4a7fe7eef85fafda1e9c3abedbda7d94b2def2ce2dffaedbf55e9b7caea7bfbd2ebf4edc3f826477de36efef739befeaf679fbdb9bff769ae99db216a52473d4ff51b7bdfaabeead9beeefdf995f769bbdc1eeb8718bf6d7dc13d575ced3ff572e4fc3f2fb5fb4eccaa98e774f8f38f6e75b367d7ff5f6fc7507c937ae727c2fd4f628b5717bb7c15ddd7d37f2fecd4fef9edffba8e556ba6184bdefb4b15dab3a4177d72a5dec1eb565faf0980da695a4177fdbb3f75c19fefd67ddfdb6afd776d3da36ac47bc8d36d93a3ecbe6ab849f3fec3869995becffc7557719efe7e6f252fee56e658e73fd9e3bb8c7b6f3ffdfcff525eb7dba894d76bee76b7c2efe999f54332fcebff7756ffbfcfb5857d9c8ffff5672a5f1469ee5cfbca9d9bf1a7c3f95eef963e504fdfc366bb17e47c24fb1ad0c66d837beaeb9cb9cf0ed4f7e390dd9e7577efbdf5d8b3c4fdc6c958378b4a0be8fcd5e7849ae63edeb9959db35f06fe69aade5f3d33bfbbeedd83f7ce1fecdba26749df2ffcfdcadd3efa6b35fd77f85d7fb5ef69f3bb58eeee64d5ed85277ee79feba317be76a7e4dae09e9ea9ff37dd155fef3466ac6bbf23e7af7f3f3ff21f0f0ecabfd037fcedfec73fb3b5fdece5ff2bec4bc7df6e0c37ef5fd3db269e43a35def6a754afcfee338ed4959f44fff77abceeafee21737e1fc3fefadeebeecdfffcd7dd47bb0af77eee59eb38790abce7d0bb10ebe77b67388c5ee726fdd9daa564fb5b79af7f37fcff797fe58309fddef6df97e5471def7a875dde87c9ed26bf7cdbcf51e631b0eb52c67f1fbfff51b368bf7adf6bf71bdfffffaff4d567bdf3efed7ec2d6fe5f8f59a1c34ed : Nat)

theorem tree_13_06_zero : tree_13_06.getBit 0 = true := by decide +kernel
theorem tree_13_06_cov : allCoverOdd tree_13_06 13 10007 4998 0 = true := by decide +kernel

def tree_13_07 : Residues := (0x1b7410c6d8bfe65ecfde9c71f7ec359045bb15a3ed9adcfa975efb4377e11ec92c946f300fb17c4d8eb3fdc6bf9d0d15c7e0fb7fee8e86ec7e7cd7ca08ffe29f6b4ebdaaed5d295adfdc7a89cf5adf2fffbba8d3babd69e6fd3513b4425d765edb6aa62efcf17fefd7eb8ffd2db737faeb2afdf795e4ff62771f1dd7ff1c5bbf5e63aee24fe3965fad53fde1d3fc837755336fb9cca4ff5f71bda5aea0bd8f55fb7a6af5b7dfedbfbfbf6fefa1b9f555e7974402ffb87fee5c6cd95fc3cfd25fb258febeff761cb626f3f7629e57bfe66fa3ddff37fffebeeb315f63288ed5b74f274df4b37bdde55f71ad5fd615b515b74efff9b0b7b47766f1efef9f5dec29d688ef73fff74ddbbfb3bbf62fbfa3ee6bab5ff3fff4fd799bbfcb8ed31d657b172dfeaa4eb787de625dafd4fb56ae7733c0bbc6d7f436c6edbff379172b69dfa4fa8a033587d7ffadcfbe7eda37ea9fef377f7ee67f14c11e77ef17dff4f5dfddf77dd1bff079977f4fb8f69f5dedbde30dee47a75caff2be9db611effb2f3f2d75c85ef6d39937259a5ef59dd42bd148f86a67f5e4eb43e31ecbe7f7f767ecffff92faff19be1cefff7f917ff20045f737ed7efce35e6c221fa9b30f5eb25eb97bf72f99e9ded3b99fbbfec34d6e002b7bf4328c96f7eb4feec7fefea329e5a27eeefa2fbdd79087fef8d7fff2a1f72b93ef866ef9df467fa2e73dd4ecd2fcd65ffc93447bde0aee87ffaed659f52ff5f1eab5fd3d90d36a2b7bf3db5e4ff8ae0976bd775d9b1a6affcacd5fe17ef34de7f2f39ffedf2fa979f8f512d6a9fdf79d77f1f1f6281dce7bb7513bf97dbed7ee33f92fba946fb7f48c7d77fd791bead77c33f74b93ce6fcfbf0603f27fed7d5f8d9bb9ffe7766c7eafadff93f0183f7cfd9cf274bbf30fbad5f627affbaf8c4bfb7d8a577d27f31dfadf6fa7f722bb779cee051be3e3fbae7befe55ad22bc7e7a57d3edffe73d3f9ecb3dfa1feacd4ffd596366ebbaf5ba41d47fc9eb6f3f7b515b2c26f2feb55e3ebfd2be69add7ff85dd41ef788b24ffe9acfd2cdcaef39d17f98bee7dd987df2753be153fffac7dff8427aef7d17dddf9169e5315fdff8ddfcb5fbda4c530bf7b5001dacb0dff77e6772dee5e67d3bf7a75e935ebc33657e110d9eb1cfdfadfb3be88013ffa27fbffdce1f663fd7d27fffcdf9bbfbf9f4de31f0b5c9ebf99587c4a2f50aee6bde96693b2672dbde84ebad3f3d37fde21b6e5f53fd4eb9789dec31ef6deebe5bc77cbfba6783ff62efbbeefeebcbfefa3dfb9e20ca3f99dfbfbb3dfe55fb16df9f7ced7ffaf86b301457c97ee5b53a27b3ff6dd8db0bfad8f740f33b9d5ab7cafd6e919ef87b5c955fed3a37a9ae32dc74ff7667afcbfff3feb5759df17f7d1bf7737f76ecbbfff3bdc45ae50deebe7dfde3d9bb8b7b4367ffdcbb6a2b6a1afead63bea9eef7b34becb93cbb6adc4531bea335df5ffffb3feef17d99ff7a9e51bbf3d91b4e1bbfdf5fc6937e92fcf0fea6cd8e9dff877fd008ba79eaabe7617dfdbf7f7f6dfefb6bd597b7eabc6f415d696f63bebfc94ce77db32abbb04ff2e1eff2ad7e9a71fc91dd719ebf768e3ffaee3e3b91bfc9ea7befd535d7fb3b6d2ffc75fafdffa3cfdd1955b6de9bae908b722b2fd9e5af5772c5777ffd3ed6bce4578efed6a52eadd56f5cb5be51ffc414facf9f8dd85c5dffb7c1f8ea2c2e7f58eff35c6c8fa37c033d8a4d24de21fbb0b7deba57ced66df16a3768826b0dfbe38e5efcde99ff46d8c20bb7 : Nat)

theorem tree_13_07_zero : tree_13_07.getBit 0 = true := by decide +kernel
theorem tree_13_07_cov : allCoverOdd tree_13_07 13 10069 5029 0 = true := by decide +kernel

def tree_13_08 : Residues := (0x57eff27f3f5bfbb0ffe5bff756d63ecf85d3c4baa5feb785e5df4b1bada77dcebf6f57a3c57fd64d9e73f728f3bb3e0605ec99c9ceeefed73a6fd24d2baaa5d76bbce85ad93ecb5ed897b3c1b4d6b5ea5ebd78ca54955e7eb72cde7e4e65efd5f674e68affefb8ccd9d0f7e7c991fa51cafe37dae14e833693485f98efd797f5faf49fbbfef67bb78bef6f155b9d1aff3b57b79b77ff1f76d6fbdf6fde9c4e37ef21fabeb96afef17eebeab6dfb4ea5fbb69f67aabfbd1737574568da2af65f3791ce959cbfea76e9b78dfcb9e875b5fa6baa7fcdbb1bb9f71cf777daf2d1c6fe27399ebb3c777cff13fbee72fbea85b63534cf87fdf8f8dff6dfef74b7f80f6ff5b47057cbcc9dc672f65fedb8b26abb9dcec9ecbe0e7da75c6d6b47f4b2ae997fe3ffc3b73e65f61459fe26fe769effb3fa2e22bbb7d0fe877963e9707ec37b5bcd0df9af2abdf6d37a7b1d7bf13f769deac30c76f74a97e862e12ec75c97beace693e9b1d0df6795ff1977d93ad7fb559bb1c2b9efa7cbebdfcaf7cda5dabc7b9777d5fbd7fa6fec7d92f03fdea7ae7f3d997b3847f4f1ffd6a2fdd3954f239e8efbc4720b3fd40bd6fbfcf2fbd0b7bdfe2b297db9c96bbc608d534e26493c55e71dea67a6a9157fefed93aaabeeefbe755b1bc7914e51d5fdf4dddedb90aaadd6f07ef7ba9037e236bf1cb3b63fff3d0f5d4dbdc9a146df7ef73e4b677f33bab9eb1ef7fbdf897deaa26765b59a2c7f3b77b66a5fd3f56ffbdbba47adee7ce3bfddb17df5dc935feffed6851bff7b7c8f9f77be340d42d8e839ced461eadb1705d8ffa179aeab7f7cbeb2df377bffbf6b4bccd8feff53dddca0f72ff3b77f76277f4aa5f55b7f5f3f67fd5512dc8f2b65f3fb3997c03e99cdfcfa6d4f13b48aabfe6fcfafedaafa552fee46efeedcff4ef053bbbcaff7f1b33d2d6fdffdeecfb4d7d3efed5759e85ff1ba0e8db57862b739c171b42b02c7deef9f13edeffd8a16b7ff7fac93bafbe8dbbfdc73e77b5e25ddbdff6afcbfa566deedcfe3459ada6e64557be91fbdfef78d79d5dccfee6d27cef7efb628593bdb2baf0bcfffc6dcd38fd6c47ec095def7e0f6bb55509db7bbb2fbfab8a7289e3d8daae7df777d555c9b7f7fea89565e657b8e7aa3c926472cab1063dd6939dbe94d47fbded0bdf4f3fdf6bd02bfcd04e23df7179c4f2a9cbbf456bff8f2fe21cde99bcfe75e57bfc0f49be37f65febdfabeee9de3d5ba5b3ef53fbd7d3e5f79d438dd9aadfeb5c9bee98ffa9e6fb0b8d97c967357de93ae374874617e952ef6e30c357b96efc8fdeb8de5ecb6fbd54f59fb0b3dadec37e0e97c69ee17f0beddd44745fcdff796e7f647f9a286fa67cedc3ffc7fe99754d2fe2d6b63ae5be707d379373b9dd564d1db7fa6f4e63b933d3ea0e2daff6f01fed2ef7fb6ffb1f1fbfe1f32cac6da157df4e77dfc8ff3eee3cdd799ce47f638b4f5beeef38ef9dd8ddb3fe55d65fadae179d3fb1ed976e57fd39a97389ecfa6f545b16a2eaece8bdfd55e6f96ddfa572dfb6d57d77e8f7f569d7d5f84f7ec72397bf6fbdf6b6ef8ffeed9edeadcff58b9daa8f6f7d1edde6f7fddf92f5fafe9ebf719fa12c96cc172875bec7f538a5f8993e7ef0b9b331df7ff51672e6fabf7a6727e7b34ed7e7aa92a531ebd7a57ad6b2d83cde91b7ad37c9b5a173dd6eba555d4b24bf65ceb7f7773939937a0607cddcf14efce79b26bfea3c5eaf6fd73bee5b5d8d2fba7a1ed7fa55d23cba1f37c6b6aeffda7ff0ddfdafcfe4ff7eb : Nat)

theorem tree_13_08_zero : tree_13_08.getBit 0 = true := by decide +kernel
theorem tree_13_08_cov : allCoverOdd tree_13_08 13 10099 5044 0 = true := by decide +kernel

def tree_13_09 : Residues := (0x32f47fb7e8ada853f7daf56ede3af3b35eed0abeff959f514b6d9feaf4badd9433bfbf2976ff9d6f6ffebfb7f427f2ad4bbb3b6ce1ddc7fd7b33927f069c37fe9fea4a99de484a50673b67e4af5f47d7a8ceffafe0eff9363cf22fd3dffbdbae7eff7bdd7dfedfe4d6fecd6c47b5a1dfd10ef9cc53d5eb579fed5fb4a6bcf3b59a53fc89e74d4cb42b6a3afc5fa5eef6dbfdcbf269ff1b6bb4411997efb1dae0a7bc0e5bb6767fa76aa5b5c68d991d3dd12bedefe9eaf867d6bcab6a849bfaa45bfb85971b1dd2efaa6e4fc132d1bf52df737bab5db9ed697977ef9fa96effe4c62dd0adfd67ec32ce7f4915edd16d39138ddf0a286d6e3cf5d774c6fe5bf7b87bb45f51bdb7bfcc78a7fbb9e373d4969767f8f5b6a3ccb70ebc7fd73d7ebd63d6b9ef9eb3efef855e2ff599d0d60762f346be5470ab65f5e1eefcddd573f5bee69709af0a30bb016de27c78fd6bb17bd3bdfe72fca1f3febffb1e5500fb89cfdd9e2d27d3e06b5fda06edea7fc42ffbee2deedb070fe873fb8b6ec7dc7eebb1bcdcbf6e3cbde3b5cef1be7ca3803f6b87e5be056da15fdbedef4ead47d81f23e7fddfcbb1d7a39d8f657bbf5e8fbeadde3e5b8d016ebdfadeeeaea7a77ebe5e9fffc2b5a7e7f78bb3ceef37b2d510f94797cfefe3f1db39efdf753ac9356c9f6e9a8939313cbbbff7ffbfebfd76ff66ef9d7eae3eed4adf8bcafb79d1793b7b3f6bf4d926d99edef95b9edf93d5dffe7bb53fed2dcdbbf0f4f27b3715f3f0fafc3c0bebfaebfefcd7bfff28bf3fdd6f79da9fdedbeedfff5656cdb325a5fda9fba0de6fd4c0bc7efb77e76db83f7dd09f5f9efbf5f1f77f8f75fee7255f1bdf0f20fec8e9f3ff7d5ef4724f87259aebebae9d46fe97f62b975d7d759a4e1f24e2f7abeffcf97137f04f0fbd8faa4e77faef1feef8fafdf79faf90bbefc1db6e7eedf7e3d032bf67b05df95bfa5a4cdb36a6afffb77db7bf95b9ef6bbfcfd14fffdeb3f7fd75fd7d03c3f5f0fcfa8ecde4f2f0fddb3b4b7fcadde7ffbabc9fb79da9f7b799b649b2fd6fcdedc9e8b9edf53d1fb52b77c757eb9f766ff6ebfd7fdffeffddd3c8c9c915976f936ac935caefbf79cdb8fc7f7f3e9e29f08ab4decf773cdd1efe7e5ad43fff97a7d7ee5e575777b5fbd7680b1da7c7bb57df17afddea6f1b9c5eb8dd3fbbfe7c4f81be2b572f7b7dbfa85b6a07da7e1d6fc01c53e7d8f73adc7bd3c76fd3b3d8dd77e3be376d1dfce17f0e0db77b477dff423fe57b7605bfad607cbe4b479bbf391df00aa78dffd7fcf853f4e7fbdcbde8dd6bf1e3e47b680dd0c50f590e9677dafceabbb3f7787afa6d50e2a7d62cf46e06b0b99aff47aa1f7f7cd79f79d6bc6bd7ebcebfe3d70ed33c56daf1fe6e9692bcec79ddfe51e33fdedbd8afa2dde1defda7f632eebaf3c76b61450fbb1c89cb68bb7a892fe734c37e6bfb50bb46327ff7695f9f7ee9e96b79dbad5decefb4afd8b4c83f27655f74bb8d8e9a1dfda255fd92156d53d6be61f5797f7b7d48bbcb899b163ada556e5fe6e6dda703de5075b8df7e998822dd6d8ff964fd3bfdb6f77a5fa3f5c56d42d32b2e7913fca59adcf3d652dfab7f9ead7abca339f708bfb85ade236b37f6b27fb7fbebbdeff7e75dbdffbcbf44f3c6c9ff707f5ff7315ebe2faf527e6dce60a52127b995257f97fec3960fe49ccdebfe3bb8736dcddd2b54fe42fedfd7ff6f6b9ff6e94fdfdcc29bb5d2f57f9b6d28af9a9ff7d50b77acdcf5c7b76af5befca15b517edfe2f4d : Nat)

theorem tree_13_09_zero : tree_13_09.getBit 0 = true := by decide +kernel
theorem tree_13_09_cov : allCoverOdd tree_13_09 13 10067 5028 0 = true := by decide +kernel

def tree_13_10 : Residues := (0x19af734bcd4891298fe7f7b5f5ff4bd9b5fa1d772d2df1fd59e21862d569def4defd3c2e5f99f9afca3bf8bcf87dbebb5b4dffbd0f77df59cd0e7f1ccab8795ff9fc7cf3e6ac8b1f3cec25285abfbff17d779bad3cf733018e3cf4fbdfee4660d67a7bb7f0cc3bb37c531793de6b1e85fddf7effbd57a36e4f58ececa6e5a7faf5ff52dff0ff9663d7eeacf5fffcbc9becbb63fc8273d77fa7ffdc0b69dbeff99f5ecfbdedaf7595fe755efb9feb77dcfa0cfdfd65368dfe7fb1e13fd3e3fe2b95eceee1f43ddba758bb96af1bebe77ff9b66b7f83810eda8f5aeb59fb7ef9b9c7af5b7cc5b639b975f6eb1a7fda965e5df3863f8fd94f2c16d5b1ed8ecfedbedafed3b9a77d7edbef0dfaff8b14f5fdd32dee078ed96af6b6c3ead96ef5b0865ffcdfb6edcbe06f319f80b986a38f7e3fe8f9c5fae386f19f5bea13277b4cf9bd9d5bcc6b57fcafdbb1fefaf9ebcc6eae1838da4fe355c68ceedbb851181adc75f7222bd7dc5f6ef7e26bde82f9398f1d6cfdf7319fa9fd17e242f1fc2596ced3f70fd1eeefebf7f0d6b3bbfff7e67ea8bc871acd37bd6d371d1ff77c7fab73bcbf922d29c24ff32e626faffbbfa597fc6abe3fbafffbebc1de54dfd99fff92a1f567f5ff2f9bb5f57e8fdaf7bcef5f3da975fdbde78e79f6c5f9979fd5d9def8cd66cbef23def6fa7397feaea9f23ddf7b5f1ff2f561ef6b9a3fbc32b7639d3bdd4f5db4b7bd6dd65298fd77b919bde343f465addaf57ebc8d7efa9caae0738c670e6c0499b65cbaac5fdefe85f6fdb87e4f6b66cca1b2fb6dcfbea9bb9bd9e9ff75e9db1ed61ccd1fe848f96dfdfdf876f33f937672eff3d016f7977ec278ef582d9675b3ff4bb64b2edfddfcfff7d4f4bcafbffcfeefedd349b74bff36b9a6d06bdc790dfba7bda02f3fdd39bb27f33db87efefeda7c485fe2cce1ade36e5ebbfe5e6f677655f7cedb7d3614cd9b5bc9f876fdbe85fdefe8d574e9b66480d9c398c7381d54e57dfac4f5fabd6ed698bf0b1ef66277bafc6529aedaf7b4b6ebcaef72e71bb530f7f1675bde1abd3fe3eb7beef13e55d5ffa7397dbdef13df4d9acc7dee6eafe7a67e8dbe79c79ef6feba56f3ebdcf7bd6fc5fabeb767d3febf9abe1527ffe66feca9ee0f5f7ffd77f1f558ffa697f77fd7d919d33fc90e52d127f4f73b57f8fbbfe2e3b2daf7b2cd6384f455f99fbfff7735ac3fbf5fddde2fc3bf2dcda690fe3d091fa2fe57e633befcdae3c6727d05ef591fbddbe8efaf5113beb8ed606228776ddcc58eab1fc96c7061d5d8cf5e7d7dfe376fd4ffab58cf6ae6f67ccb7b93215f6be63d871d7e8e7c5ff1fbc715867407e633d81f4eddb7ecffe98436bdda6d5f0db5bd5a6dc781ded32efebca347fd7ec3df6dfafb96772dfd6df6dfcdc6de36ada0d3ca6fc7f1873ee9e9a56ff9635dbeba7671b68cfb6bd78e767dfb7e6b5d6bc56dc20707fb59b67ffb9f5f63d5a7746b976ef0be1ddcdea751ff1f2ff21e37f9fec5b29afefcc17cefbb5fe77deab9fea6bbd6def7cdebe67fdf6e5b40efff97fbaf3904ff1b74df64f4fffebcd5dfaf19a7fc3fed2bfebd7f969d94dcdc6bc9db17aaf7fdfbeefe85e359ef27a328fb3770cc3fb77979ac1989dfef7cbcf1c60333bcf2d767bafa3ff7f5685290dcf3e344d59f3cf8fe7fea78754ce3f9c2ce6befbbc2f7fecb6b75f6f87cf47f714fd67e67e9d0f2fdecbdee5aad18611e6afe3ed2d3bae17eb66f4bfebeb7bf9fc652244acf4b3bd67 : Nat)

theorem tree_13_10_zero : tree_13_10.getBit 0 = true := by decide +kernel
theorem tree_13_10_cov : allCoverOdd tree_13_10 13 10009 4999 0 = true := by decide +kernel

def tree_13_11 : Residues := (0x1f979b3fdfead5d6e470fdecffc4f4b3e4ac0ba9bd4bbe1739dbf5c5fdbdc9f88999dddd337ad7c4df4e5f319eedf375ddd6b57fac96b7803b7a7bd7d9edff773d1de6d675157b27f755cc95c3e235db986ffbafce0763bf9efbc5df4b5f8da5ffe3fbe4a5bcffee3bbde6ebae56ebf6ab96ac66ce765f1373da3773b6b7bbf4e97be3e9a5cf634369ffb3b3ebfce8303cf1e68daff405bdeb3766a2c4f5dccfbe6b7f5ae6585fdb21f57eed0c50dceaa7b9b629c16f7eecb1f9edcbffdb7f76effd557de507af0b6363ff9b075f297fbcedd0e5bdc48bb8deff781abf251ff31ecffabcb3b7a6efb6ee6d32ec257f39fd35f4cde07c70d7d61fb405669f593ccd3f73d7516eb6b9aabf3adff6963d41c19e3d9feef425bb326a88e9f4ffd342f1fe19b82dedb0aaf5bef7ffedc761baaf7fa7af3fffafb75fcbc7f313fff9fadffdf393d7de89b7bdb4beb5c2fedf7befbaedb759e7c62ccecfafbd9f19e8eddb4af36177f8f67e15f85e5b7aee2a3f0b845ddc1b77b32dbdc63993cf0fbded51fb667ffd9abbefd3b6ceffeee741e9faf306eeef9fbe0ff76ef5a1ed62d9446d98777e0adb48aaeffbd73ff92fe57efde97598f1d9139ef12a6a9dfdd3edbf76f1bec0c656a97adfff75ba479fefb0b3ffe624b2a7a7a63ff72945fef117dbbb4f7dfd7e9ff6cfbcfe57f2db2322f29fbcf4eeebf3bbae53a9cf5dd49d99ff9e39abf97a9e5f7a77d6dd3b3fddf8e738bd757911deae9a40df5f3aaa7ddae2fdd4fcded466ddfe0a33541e7e9ff54e9e8d3b2c77fd8b763bf7b9aac9a7fbaeea38bbe5da11ef6fce67effb9c4fafffe9fb3ff9628fffc13e89f17b6c2fcd7ef602cda96eafe97ff3ffbbe3be9fddb149df68b17db66c0d9b6fa345bee4a36efe5f71f77ff3ffa5fd5da56cd01bdfacfd0db7a3e45f20fffc51a7ff37e5fffd7c8e77fdf99cfdbde216e9f74715dd77f964d5677bf71bb46ffb8d372c5e5cabfe5f9e0ab3141feed98adecfcaefd1d6ef95573ebec0965d5ee227abaf4739c7eeff372edafb97be9e57a7f5671e7fe66e4aeebce5729d7773f5ddcbcf7e53d13136d3fa9fcf7cdbfe5fafefbcb776fa23dfe8a53bff197979534919fff3437dfe78976bbffed7a55a98c0df63dbbf6df2efee559523de7226e3c66ba5efdfa9fd27ff3af7fdd544b6d41fbb866d88a6d1ade16bddbbfc1f7e7dddd833d7e5e0b9ddffdcdb72fdf7566fff99b7e2adef7c3cf26718ef6d337bb60eee88743f151dd7b69e87ea1f9bc7fba1b3d4b6edc5e63e6f7d7cdccd18f9e6bb6dd77df7bedfd0eb5f4b6f7b645efaf273effed7e7fff233f8f4febb7d7fff3d797fbd5761b8edfffbdf6bd5436ded07661fe3d0b2ffcbe5c4559337690bddfe6f1e60e0af1a5bfed73f55675b5da2baf3bf2ccf26be59a80b7e1afac38f81eccbeb2fe73fa90dd32d9ddb7dd97b734f57fcde33fe293f5607bfdec77448ef69c2edcf7fa53eb8367ff1b1b43d7829efaaaffddbbfb6fff4ede7e34ddfbda0e51b677955cec28c2ddfabe136fe8699d6bfb59f7cceebc8d159bb35ef680bfd6c59e3cf0305cff5f3737fe5b0b1bce965f1f7a5cbf77b5b73bb16f3b23e9b9cd98d5a755bf5da9d75d9ef771dffcf6949f7f1ffe96c7eb4bee8f7de7f71b81cfd77fd8676eb11f0ea4ceabbf937aa2b9ad9ee2f3bbfede6faf797b7007b5a4d7fab5aeeebb3edde633e9cbec8fad7b32eeee66447e4ef6fe8ebf6e73a1f74af65740d49f34bc8ffcdefc389daead5feff367a7f : Nat)

theorem tree_13_11_zero : tree_13_11.getBit 0 = true := by decide +kernel
theorem tree_13_11_cov : allCoverOdd tree_13_11 13 10093 5041 0 = true := by decide +kernel

def tree_13_12 : Residues := (0x7effad1ff7db557d17ff74ddf3eeb0494b48fdcafdedeeb7a3b1e575c582b9d3dff9c9fcab7f94abdbe2e2f760fd9abd33b913d72efbf0a1c34bef612fff8b2f4bd57b17991facf13eadffff5f575547d79f39a6f79dbe5dfbeb79c7dffb4f3a6d96e717ae6ef4e0d68b2383a31fe9ef5fd34035efff55b7ff53c17df7ad773fb8f9b935df5cfd0c7df644e1ed7a4f5fde0ffc6afaf2c93aff7bd1df892de05265ffff79ef1fd5d6cf80efeefbe60c18f86efb39f52ef1d7cff7f1773527bd07c6beb5f06ce7dd7663a396af76f19feed9cdf42ee69fdf50fdfa1bd73dce39c091befb76bae107ff7f9df935debed737db4bc79b3f93bed375eb9f47d5ebd0cbfa7d507167eff03c4bffff7d7e957e32fcf1b1faacc87fee36dfb7377bce71efbffb35befe3e8decfffa54ba3bdc797c74d9dabb5ec7e5e6504dfbd6fddf3496fbce8f44f9fbfe57f3ddf62bd8b7ff2e4f3ea682f1337fc8a5000cfe7e9cfbf81bdae7f0a1e0d1ba5cfcfe42bb71bfec75fadebe33f2abfdadbdbd8b76d0cf6be6ff88f3be457eeb76a2bb8fa7dfe5ff6d1a87d5b7fc75fe556d0a9fb7e73f5fe76a8fabf8d9bf9bc2effc1e19f3dcae7a3b5bcd37b5d6ff6777be6c4ee0e56ff0c0a3edbf05dbf7f76fbfe767dcb7a9cee45e667632fcbd86c573651dbd3537b3f1b1c8fc26ef6aa2795afbbdbfaeefec368ff17d6f77af6de27f368a678befcfdafb0cf1e67fbfccd3f5e36ffddd2de9e6892472123e8b3bbdfdea3cf86f999cc75bbeef7682bf76fd3224dbdefff77f5eb7c3f366fd9a7e73affe66ffd732374bcdaa7ffee99c7d6dbfbb6f3ac5fef37ec6db7555f7df8ea59afba5de673950eee72ca99bfbb97313f79dcbfcdf48375b6eefc7d047fc3fe20be3f776daec12fb3fd3b9efc8ce9ddfd99534e7770a9ce67ba5df59a571fbefaaaedb637ecf7fa35cf6ddfdb6be39977ffe55b3d2ec4cebff667ff5ce7e59bf66cfc3ed7afeefff7bdb244cbf6efd416ef77ddae33999f61f3c57bfbddcd17c484e24916797b4bbbff6c7afcb33fdfe678f30df5bf3f7d1e6516cfe47b6f5eef6be8ff16c37f775fdbddf5a9e4556f7643f138d8fcdecacbdb8a6cea361bd3f4c6e667a277395ed3be6e7fdf6efefdba0fdb7c5030ff6a70772367deee6ff6badecb3dadc5e753bcf98783ff743d9fd9b1fd5f156e7fafce7edf950b6aa7fae3fedabe158b6ffa7fbe5f1dd456ed77ea27dcf11ff67d6f30b6ed1bdbdb5bfd54fcc7d7b5fae37fd8edd427f3f3a5d8b07850fe75bd81fdf397e7f3000a513fecc8f41657cf274ffed1bd46fbbcfea7fdf9f22f173df692cfbbf6bdfb20a67a7e37add5b9b2e3e9e3bdc5d2a5fff37b17c7f7dacdffdf78e73deecedfb6c77fe13355f8d8f3f4c7ea97ebeffffd23c0ff7e68e0abe5fd30bd7abe2f9d7aecb7dc9fcd9e3d2dbeceb7d7bac9fb9feffe0875d6edf7d89039c73bcebd85fbf0afbf967742fb39b77f98f6ef569c5c66ebbe7360fad7d63e0bde4acee8feff3eb8f74af9cdf761f183067df77f701f36babf8f79effffa64a07b491fb8bdeff5c934f5f563ff07bfaf25eb787226fbe30bf3afbac9d9f1dfceeb5efbe83caffedaafff7ac02cbfaf797f8c5c1c4d16b072f7675e8e769b65cf2dffbe39ed7dfba7db9ef659cf9ebe2aaeafaffffb57c8f35f899e8deabd2f4d1fff486f7d2c3850fdf74ebc89dccbd59bf06ef4747dbd529fed53f939ffbcb9d41a3aea78dc5ed77b7bf53bf12d2920d77cfbb2effe8beaadbeff8b5ff7f : Nat)

theorem tree_13_12_zero : tree_13_12.getBit 0 = true := by decide +kernel
theorem tree_13_12_cov : allCoverOdd tree_13_12 13 10111 5050 0 = true := by decide +kernel

def tree_13_13 : Residues := (0xd9bb26bdfbf7bc2fdf74ff2d3c4e0acf565fbbf7762edb3f74751d33dd9df6df4f03ecb32fa3ff1aebec6779ad86b8fd5df995f9e5e57763dfc3defbfaadf6dab2f52aebc9ff09fea7f5f078ff7afef7f1fdf92fed3576da03b56d3ca7df5f9f28ddbefff6f4360feecf787437916af4e83ea6ffdbf902f5df636e39b3c352f92cf72e83efc5efadef99dbc913bfd1625eed99be6ac3d6eee3f898d5d62d5d757f7f1f652b16c5677bd75abfee5f5ee9fbcfbde77af5eaade7d1f57ffd77b5acdebb79d5dfaf8f20a337e6648876abdfacc79b7b47d97712ff3f7f77b72de6fa5ae68f89c367b14d1ddebecf1e417ecd3fb4ced5fedb77b9517fb75dfdfee5bf7e52dc3373bfdfb6aabf2e77ed78ebbb836cdffc7fa2d9127127cde9ee76ddff3aaaedcfea46753c7593b3f1579431a909dccca4d77feefeaf1a6eedf7fa6acffd172e5639c72b9d661adf9fe70b1d98fff036eaecefb3af6de2df3aa6dedee7acbd2e5eff7fffd91d9c5ce77e97c3fffca737d7df5ff8f2e4b53d4efdaf89eafdfff4ff7ab2dff7f57f17abffdd2dbad9667fb36f9bb37333be174a2f4fbf2ffc57bbbe4fe7caf30c4fd810df725bb3fef9b7f7fc3eebccfac57acdebf1f5fd6d6f3e5bfbdc39f8f1c090c31da177a5a0de46ad38c593e6063efaff2d66dbbb98fd5e6e397ae5ffd57bbf7abd4fd741c5a9becb5f07b6a5ffbbf5338e3b5364ef933aedb5358bc347fbd1fcf75def9f572fef983b4fd17cdbe5eb9a797bd3f0e7fc7a3a3ffd86daa7b6e8d339d719dd2fa7f9dc6b9ebce54f43f3679f6b57cd501167f30b7ff6d0abf3f325fe9d5fa7ffaf53f3fed1bdb73550d6578fbff2bdc5fe3cfccb3debca5dfcc32befd077b6bf6d7d93c3fe2fd5bf2f6267ceeddf7a51febbaa74f0faf1a3bf9b9d3c9c3bce3a57a971cf70e4f2e767f7163d7c3cb95775fe297beeddcf991bd3f6afd1ff0f26fadbf5b7b82fdf530cfee94f5ef34cfcf1fe8ef53ff7c7a9ac2ab3b6f62dff3f2bd7ff97eae5fe933f3f542dbffb433f9a202acfab5be79b3f0bca9cf5e758ee7f97d2ee63ae732c5db7956d86fff17178ff9c3f2f7a79675e9f6cfa2fcb7067dfd3abe7deebbcfe2f7f8b0f46b2b6dd7327dc9b2b71c732bf77fe95b783eb4df6568e0bafcaf57bf77aaffe9d7a71d9eafc67776d9ad3fd7df1819f268c72d589ec1697ba16e30c240e3c7e70ef7f69f3dadafebe3f5ecd7a8d7ccf5df0ffbfb67dff37693bec206fc8c33d4f9fc9f777a8ffd3f7cbd14ba1f7333b3767db37f99a6d76d2efff57a3fabfbfed357bfcbffefd5e47d6fdcaf2b49d3c7febefafb394ffff0fa5fb9ce8e6e26ffffbfde9d2f4d79deded9573ed1edbd737dcdd5db03ffc66e3439fe7ed619ae7538e71a9d3a2ffcd597fbeddd963d5fddffbac94ccee425630a7aa3f3726b8f2b9895fcedd5573feedb9de5ecf9239226d17f8ffecdb07775c7adfb9d3f555b7eff73b30ed29fbf69dfefeebb7fa2a77bb6dfeadccb7f2cdfa09e3cdf5eee2ca379b0e47c59d697d9ed3b7bbfbf3fd23ba6f8b7b678cd7ef55b844999fb31413c7d7eeae7b75ecd6b7bafffabe2f9ed55ebd7b9ef7cf7e5debe9dff56baf7b9a8da3529be3fbfabaead1aeac647f1dddaf0d59f666dde91a2ff7224f6e67ded7de8fdf05d3bcd27d2b0f3671db1beebd027f6ffd95f05cbd5a27b0b87bcddfc1b0bdbffdf6ec53e7ebef94f2dab7016dbab2dfd27efe3fbdfd7bfc783ebf95fe43fe4f5d52bd356dbed57f7def0fef1bba9e9e7ea67eeafc7586d67b98df5d63ff17d334df03cbedbee6ef32e2b8bbf36dd1bbbf77e9abcd41c8f2d3fcbbefd0f7bf7ef593766d : Nat)

theorem tree_13_13_zero : tree_13_13.getBit 0 = true := by decide +kernel
theorem tree_13_13_cov : allCoverOdd tree_13_13 13 10529 5259 0 = true := by decide +kernel

def tree_13_14 : Residues := (0x39ddfa96935cd9f478a9ff5f954f879e62f2fde773f455d295f7fd16ab6bfab5eaf5f3377c076e4879757a8cecfec6ffa7f7baff6c73877c2bffd9db3e0fbbe71fecbad5d758c09deefc23afc5136b687cfbbfd73f0b2a24e65f8ffbe25c26f4fddf8cdd61b6b6891dfe1bf7e67fefc3fdddfcc3b56fda97f3ebffedff6f3fa97bfa6eb87fdb957bbedf8dff0d3e95bd99ffa9d4fe2f2dfcb36678f21637a2df54335de6f7fe4b4d82dd51b7dfb5e9ec43cf594d6ecd789bcead5f7abbfbeffa5613af3ae6ab1ec3db18c1dec3ed9fcd5e7748f7fedb9f93379efe5ffcaef7e6df79ecf75d9fffa46f5f95bfe55fd9ad773ebb4e483b891ee0c225b5fbeb7cad4dddbb5c0fefdf7efd3affc5d9cfdf7a7fd65f97fbfff6b373cc4b7d6bb5f4bea443b8fcaefe0f6cb4382ec76affdfc2e96b5f88ffbd9a5a7edf3dcf43ad3f2c01dc2a7ddfbfd134f16f760fdb6d5facf7378dfbbc72b8ff75573272fdff0e6fbf2d65aace5ce67857df187ee57d3f96ee37d5f28544afbcdf44d8dee59edfeffae6e6805090df57b4b582fa6ad7b4af3dab44d8e32a24a9decbdf5e87a1cf95c6dd1a5b97777ca01dfd5df0ee5baef4a35c79f9486ae478e49286ffcab947fa3d937bfcfef295897eb737ae1699296af7eee5def961f2e3b56acfdd7f4fbbfa7b11b1fe8d7868f5af5623f93553da72cedafdf9fbc757fffcdc1e28debdce6ac11fedfeb271eeb5edffde25ee79d3f3f3b7d67fdeecb5db4eb7f0f8fd9ffe3f3321b15c517e2f460ac045a7bffe64ff5e03779537e9617a8db2f1b5679f5cf73fbf9add7e99f2ab9cefdb9f2efcbfe7961758bf15c989d2235bdafab837e7efff6ff71ebf18a110dc9f4bfe765d34e759ded9914a71e96c9bd0a5bd3c1d89cfcf77f62a7ddd75dce5aefebd7fe8db66ffc7bbd3ce37b752f4aedec73cbdde3ff66db17febd7f75a73baebbbe546feef3f391b83cbda50bd936978e52899b7b9ae72cba6e7fd2f93b088518fd78eff6fff7e7ec1d5f5bdac44b9193a8fd1ae869e7fd3f74f9dbf739d54f997ebb59fdfcef3af9e6ad8f4db15e8697eca9eec07aff267ffde5a2035062f47e8a3a8d84ccfc7ff9bf1f0fed72dbad377bfe6bedcfcfcb9e77a47bffb7ad778e4d7fb7f8835673bd7b14783b3fffeae3df9fbf5b734e5bcaac9fc46af5af161eb17f8d88de5fddf2febbf356adc74f869f7ba777ef5694996875eced7e91a94f7f3fdec9bc5fe29d53ff6149271e2756129f9e3ac52f75da770fbabfb8053eeee9da58bb63a9f385e17afbd37b952454c71b22d5bcf52deb565f41ad2deafb090a0167675ff7fb79a77b1b22fb3df522a14fabec7769fcbea77e18fbea1e673a7355a6b4fdf670ffbf4e4ceaaeff1d4e3ddfb1ecef35fab6dbf06ef68f2c8bfdfbbe543b8034fcb5c2f3bcfb7e5a59bdff11fad69743fbff56e3741c2d36f07f753f1dc2257d2fadd6bed233cecd6fffdfe9fa6bfe5efbf39ba3ff5cbf7efbf7f03addbbb2b53ed7dfada443077891dc1272dd7ceeb59bfaa7fda9faf625fff9baef379efb67ef753ffa7f79ecc9f9db7fef12ee7ab3f9b7c37b8318dbc378d5675cf5c86a5ff7dfdd5efab573d91eb376b29af3c23797adfbed8abb41b2d27fef67bacc2afb45ec684f1e66cd3fb4f47f2b95ff99bda97cb0ffb1fb7ddea9dbfe1d765fde95fcf6ffb7ffd7cfe95bf6adc33fbbbfc3f7fe67efd87fb8916d6d86bb31fbbf2f643a47dff1fa672454d0fcebfddf3e16d6c8a3f5c43f77b9031aebab5d37f8e7ddf07cdb9bffd43ee1ce36ff5defe5ff637f37315eae9e1276e03eeccfaf57ad5fd6d568bfefa94baa2fcee7bf4f4679e1f2a9faff951e2f9b3ac9695fbb9d : Nat)

theorem tree_13_14_zero : tree_13_14.getBit 0 = true := by decide +kernel
theorem tree_13_14_cov : allCoverOdd tree_13_14 13 10627 5308 0 = true := by decide +kernel

def tree_13_15 : Residues := (0x2ff693efe543fc79e270360c39c5e7addb77f92267f5d0f6ba87d75f189e4e1ac591fd50c9f19eeedef7e17e9195dbffff6f5ffde5c51f9afeeee83bef778ce74aba54607adfac93fa6af35e1febc7e29f1bb7bd7fcf96faa587f2d2f7d73ca0bc4e5d97e7ee632b8f16ff8ef78abd3db27f0f1f3e7a9a6f5f9c9efb27ee7fb0993cdb777cc1ade7de8332cff3d728ebddb763c285a8f71dcb4ad6dbf94ffad9efbbff43ca60dcebfd96f9d8b8bffe6d7a9cb79bc1be8dffd01546c15eeeb75bac8e95f8e9d4e2beee77be5c37cf7bc62af655d781b634d9bb65bde65cfb775d7b441dcdb8c179f3aaf3a36ccaccfff7b23fe395b7cbe977dbbf5ed79ebe89ba7ffa3abf75d1deaff9fef2ed7befcf185b2d79f24ff02ee9838fa911ffbf6ebb6e78a9ce4aafbeddeb684e49daa787d7dd7d52e64df5f3ab7190f8d149e8b569a9db5419f1467248dff7d7fed16d04bee8e7ee8bf37ffb0fc7f5b27fbfa1d97df6463157fde6ed7edf76fb7405cbfdebfe762a8c3e7f751b45fb1f67ef9ef39b4ff7df4b0f5fddf21fbf7a5daef8c6ff5aee7f73affc7d727d4876cfff9a0365bfabd7d5defe9b56dfba977fe365e75dee74dfcf95ca5739f30ba3a75fd7739bbafaeff295c13efbfe15fedbceffd75fbadaa6175bbda34b14b1bdef6a1a9cfdcf3755bbc2fa77b755e9eff86075a7dda88b77444ec157fed93dfbff33fab7df97f73a69cd5dbffc5c9bcaffd7b5c6ae6f532add5f6f5f8f4129763ffbe12fd7b857fcf6b4df7fecb4afdf5d8ad736d3ab5c2affe1316aebd2329c0dd7ad13616faca7bbebffae2cd5e8fec51d30ddb2c35a01b5d3e3ffbbff35f73d47b5bdf5ff776d5bcebba1d9aabb85dfc35f7d9978fc4df7746e4a3d7f79efebc52762eefb23f1e99befac3fba1dd559b85dd73dab6eeffafbdade2bcefacffddffc7cbad805ac34dbb0cb8a37f17ab3475ffd7dde535f686c8b5ebb0394c4bd7568c87ff543ad5cb6ceb51bafbf52d37fefb2d6f3fea1debf487dffc6e9482f1faf6fabb54caf67563adebff53d93a3ffdbab3965cefe9fbed5fccffdfbc9b7fea837222eed115bbe5ae061ff797aaedee5f43ddaaecf3bf395856f7bd8d28d2c5bddae8655b5dfaebff73db7fa87fdf7c83a94ff75f5dd9ceebfae5c5d0cf9cea53a9f3fb2e77bae7a6c7fee95dfb6ad97f7babebd5fda6c059fff36e12be4ebe3ff5cefe775aff631f75ba5efdf84fbbfaf0d2fbeff2d9cf79f7e6f8dfa2d8aefe7c31546e7fd7bfd3a02edf6efb7eb767bfea8c626fbe9b85fdfe4dafe3f0dffecfd177e7177d20b68b7febeffb124e628f982adb9596ad17928b1f098ed5cfafb2674abebbebe1e55b927216d7bb7df55273951e76dd76fdff8895f1c197740ff24f9eb4da18f3f7deb74f7f9ff57b8baefd5c5ffe5d917d79eb7afddbee97d3eda9c7fc4defff335336c5cf55cf9e831db3b822debaeedf3a67bda6dd9b2c6d81ebaa6f5463def3ec3a7dee777d472b971fa97135daed777a8362a80bffb17d83d9ed395eb67ffd1d1b9f69bfd73b0653c2ffddf79b5ff29fdb6b52d3b8ef15a143c6edbbd714ebcff34cc17be7b5833eeedb3c990dfe77e4df7939faf6595e7cf8f0fe4dbcbd51ef71ff68f1d4c677e7e9ba723d053cebef4b4fe1a55f69f3febdedd8f947e3d7f87acf565fc935fb5e062a5d52e731eef7dc17777f59f8a3a7bffaf6ffffdba9897e87ef7b77798f930abf89a358727918faebe15d6f0bafe6449feedbb5e7a39c306c0e479e3fc2a7f7c96ff5 : Nat)

theorem tree_13_15_zero : tree_13_15.getBit 0 = true := by decide +kernel
theorem tree_13_15_cov : allCoverOdd tree_13_15 13 10139 5064 0 = true := by decide +kernel

def checks_13 : List (ℕ × Residues) :=
  [(10079, tree_13_00), (10037, tree_13_01), (10091, tree_13_02), (10061, tree_13_03), (10039, tree_13_04), (10103, tree_13_05), (10007, tree_13_06), (10069, tree_13_07), (10099, tree_13_08), (10067, tree_13_09), (10009, tree_13_10), (10093, tree_13_11), (10111, tree_13_12), (10529, tree_13_13), (10627, tree_13_14), (10139, tree_13_15)]

theorem pass_13_ok : filterTreePassMulti 12365287414653734866696505230052245169297351897001272625845116541 checks_13 9999 2 1 [] = [13, 14] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

set_option maxHeartbeats 1400000 in
private lemma checks_7_ok : ∀ x ∈ checks_7,
    1 < x.1 ∧ x.1 ∣ 12294010362802302886444438162728586941215181894893900894142595967 ∧ allCover x.2 7 x.1 x.1 0 = true := by
  intro x hx
  simp only [checks_7, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, allCover_of_odd tree_7_00 7 10067 (by decide) (by decide) tree_7_00_zero tree_7_00_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_7_01 7 10093 (by decide) (by decide) tree_7_01_zero tree_7_01_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_7_02 7 10037 (by decide) (by decide) tree_7_02_zero tree_7_02_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_7_03 7 10091 (by decide) (by decide) tree_7_03_zero tree_7_03_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_7_04 7 10007 (by decide) (by decide) tree_7_04_zero tree_7_04_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_7_05 7 10069 (by decide) (by decide) tree_7_05_zero tree_7_05_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_7_06 7 10009 (by decide) (by decide) tree_7_06_zero tree_7_06_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_7_07 7 10103 (by decide) (by decide) tree_7_07_zero tree_7_07_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_7_08 7 10079 (by decide) (by decide) tree_7_08_zero tree_7_08_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_7_09 7 10039 (by decide) (by decide) tree_7_09_zero tree_7_09_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_7_10 7 10099 (by decide) (by decide) tree_7_10_zero tree_7_10_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_7_11 7 10061 (by decide) (by decide) tree_7_11_zero tree_7_11_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_7_12 7 10111 (by decide) (by decide) tree_7_12_zero tree_7_12_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_7_13 7 10459 (by decide) (by decide) tree_7_13_zero tree_7_13_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_7_14 7 10313 (by decide) (by decide) tree_7_14_zero tree_7_14_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_7_15 7 10457 (by decide) (by decide) tree_7_15_zero tree_7_15_cov⟩

private lemma solve_k7 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 10000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 7, (B + 1 + i)) : False := by
  have hmem := filterTreePassMulti_mem 12294010362802302886444438162728586941215181894893900894142595967 (by decide) checks_7 7 checks_7_ok 9999 2 1 [] A B (by decide) (by decide) hA2 (by omega) hEq
  rw [pass_7_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 7, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 7, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

set_option maxHeartbeats 1400000 in
private lemma checks_10_ok : ∀ x ∈ checks_10,
    1 < x.1 ∧ x.1 ∣ 111393584033116634467054334019869 ∧ allCover x.2 10 x.1 x.1 0 = true := by
  intro x hx
  simp only [checks_10, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, allCover_of_even tree_10_00 10 10037 (by decide) (by decide) tree_10_00_zero tree_10_00_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_10_01 10 10099 (by decide) (by decide) tree_10_01_zero tree_10_01_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_10_02 10 10093 (by decide) (by decide) tree_10_02_zero tree_10_02_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_10_03 10 10079 (by decide) (by decide) tree_10_03_zero tree_10_03_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_10_04 10 10091 (by decide) (by decide) tree_10_04_zero tree_10_04_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_10_05 10 10061 (by decide) (by decide) tree_10_05_zero tree_10_05_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_10_06 10 10631 (by decide) (by decide) tree_10_06_zero tree_10_06_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_10_07 10 10009 (by decide) (by decide) tree_10_07_zero tree_10_07_cov⟩

private lemma solve_k10 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 10000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 10, (B + 1 + i)) : False := by
  have hmem := filterTreePassMulti_mem 111393584033116634467054334019869 (by decide) checks_10 10 checks_10_ok 9999 2 1 [] A B (by decide) (by decide) hA2 (by omega) hEq
  rw [pass_10_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 10, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 10, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

set_option maxHeartbeats 1400000 in
private lemma checks_13_ok : ∀ x ∈ checks_13,
    1 < x.1 ∧ x.1 ∣ 12365287414653734866696505230052245169297351897001272625845116541 ∧ allCover x.2 13 x.1 x.1 0 = true := by
  intro x hx
  simp only [checks_13, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, allCover_of_odd tree_13_00 13 10079 (by decide) (by decide) tree_13_00_zero tree_13_00_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_13_01 13 10037 (by decide) (by decide) tree_13_01_zero tree_13_01_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_13_02 13 10091 (by decide) (by decide) tree_13_02_zero tree_13_02_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_13_03 13 10061 (by decide) (by decide) tree_13_03_zero tree_13_03_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_13_04 13 10039 (by decide) (by decide) tree_13_04_zero tree_13_04_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_13_05 13 10103 (by decide) (by decide) tree_13_05_zero tree_13_05_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_13_06 13 10007 (by decide) (by decide) tree_13_06_zero tree_13_06_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_13_07 13 10069 (by decide) (by decide) tree_13_07_zero tree_13_07_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_13_08 13 10099 (by decide) (by decide) tree_13_08_zero tree_13_08_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_13_09 13 10067 (by decide) (by decide) tree_13_09_zero tree_13_09_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_13_10 13 10009 (by decide) (by decide) tree_13_10_zero tree_13_10_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_13_11 13 10093 (by decide) (by decide) tree_13_11_zero tree_13_11_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_13_12 13 10111 (by decide) (by decide) tree_13_12_zero tree_13_12_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_13_13 13 10529 (by decide) (by decide) tree_13_13_zero tree_13_13_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_13_14 13 10627 (by decide) (by decide) tree_13_14_zero tree_13_14_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_13_15 13 10139 (by decide) (by decide) tree_13_15_zero tree_13_15_cov⟩

private lemma solve_k13 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 10000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 13, (B + 1 + i)) : False := by
  have hmem := filterTreePassMulti_mem 12365287414653734866696505230052245169297351897001272625845116541 (by decide) checks_13 13 checks_13_ok 9999 2 1 [] A B (by decide) (by decide) hA2 (by omega) hEq
  rw [pass_13_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 13, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 13, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

lemma suranyi_mod1_le_10000 {A B k : ℕ} (hk : k ∈ [7, 10, 13])
    (hA2 : 2 ≤ A) (hA_le : A ≤ 10000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i)) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact solve_k7 hA2 hA_le hAB hEq
  · exact solve_k10 hA2 hA_le hAB hEq
  · exact solve_k13 hA2 hA_le hAB hEq

end SuranyiSieve

namespace SuranyiSieve

def tree_5_00 : Residues := (0x1f475bff6e6e184dece537c3be316ffe5fcfd5fe8af4d18cdd9aeefd6ebffb98da2fd77ac1efef159a6e3bdc59235b3ca9169de4ddfe62dfb9e97c3e3fbd816d06d53473b6f8e037c7506ee77ffdbb275bd751dc7ce16493bfefbdcb6f6d3f29b8db6dcdf7cbd29eba7fabe78b83e62cdceff87b95ae953d277ba0bf5d3ce2fc7f9acb66ff7dc91536ee7a2ef6e5f0b135d3b57be9eed7eaf7f92b7343ff4fdfe7a9e8fbfbbf0a6a0b5784f7fdffff5cfd2bf41c63759175bf6fbf6e95686f62a7abb6fe3e7b71fca4de6c11ffa9e904c4ef7f677d7ffe57384587d8d5359acbeddc7e727c5be32d71d5de56e5c3787fbc6d7fb3be649dfdeb7b2d4d0b7ce7f3d9c7abd5d91714e8d6d7d735f8fad80eafb9bd5fb76f06d049278e39e6f5beb2c747b79731d1ddfcbfc3fc9ffafbf3bfb83baf3c8ed7fe5af9deeb67effe72f65787fff43bafdb5f6cb5e9dc7dd3b773d4cebd71f7dc1c67f3d5bd7fdd94ec6d15761e69fe89fba4fd7f923e1afcb50a8daf5ddff78e75577c5caeecc95ddf7f57d360dcdeeebcfcfbefe1de6b39fbf33376afcabbecf973ee0e60fa7fd0976bbd8fa760dde97fccd9c34ebc775539d7c5ea7b39f8d6f79e0bf9b375b119ffda351db6d89dab9f8b7678afbeaf7dd25c47e6897fbbaf684f2f6d00b3a352f7b58e373768d26fe6e3bdaa931fbce4bfba6ef6ee8bf317fddff191b377ffdb1c93f2cf0bdf4835d7768ef73d78bf4f7f51bbdf76bee73027d855ef5b559bf06bcd43fc0dd9d8cba34ccfd7afb5fad1f7e7737ad3996db7efdb62f3ff962b6dfe43b63b9a7967a5efea7fdcaf6d15dc5febd8eda57bf376b9e358efc52adf3bd22234b6556eeedddef5e9ef96fbd2f51ffd7b40e46fff3f99a9ef5bd2995e6bf93d6e7e77fb59a3fe93ae4429b5f7bb639c3dfb7489dffcbabfaa69a73f4be6eaddf8fb75ff520715dde2fd2e87aba0b47c7ee71cfffeffdfffce39df8f8b4175785d2fd1eeea3812bfebb7c7eed5d9f4bf3965957f574ffee44bb7ef0e71b77beb65089d725ff166b7fb9f9daf27f59ea652f6bde5667f3ffd89c0b7affe2bd2f7da7de5ebdeeeddddaa9b4b1112f73ed528fdc6b1e75bb3f7a96dc6f5fe8eea2dbd4eff95fde979a796771b709fedb51a7ff3d1b6fdfb6da672d7b3b9fbe2d7eb7d7afcccb174c6e6ec0ff0acf583f66ab6bdea86f90339df5bbef762bfbcbf47af3bdc5bbaeb04bef43cd3f24e36fffbb36263feeffa33f45ddbdd977f49cf7e32556f71d9fd92c5bb3b1c6b7bd2b173402dbd3c85bd777fa459f88e92efbd5f7d479bb47e756e46db6e2b16ffe6236bb367f41e7bdac7e73795e8fae72abb8f5cb0e6ccffa5eec1b97c6f75ba42ff97c19c1df3a7cdf754fd5bb333f7e7359ee1fdf7cfcf5ddecec1b2fabfbeeea4cddd4e8fbaab9c7bfeeebd6c542b4fd61f127fafc977e45fe59e1baa2d8dca6effaf6af3f98e0efbe3af5ccaf3bb72ef8ee5eb4dbeb6fd770bfff87a9bd39ffdf9b5dee7d69ffadc4f3d77077f73f7d7fe4ff0ff4feee2e33a7b78b8d35f6bd9e71c792482d83dbb7eaf677d5c06d7c7eb3afadac5ca3a26eaf578e6f3f9cfb42cad37b5efee499f737fad8f7f87b0e9da9eeae3ad31f68f939f8eedf4d66b2ac6f868873a9fffafb9bfbdc8c825e57fe20d9ec94fe3b79f1fdb757951bd85aa5dbf7dbf6ba26bb18e0bf52fcebfffeffbc87ab415943f77f7c5e579fefcbff0b3b527fbd5fadde5f7ab72eb2343e9dbdd179ddb2a24efbfd9b4d67f8fd1cf2ebf4177b92f2a5d6a7787fdcecd19f07479f57f975e52f4fbecedb6c7653f2dbdb4ef7dff7249a1cf8ee2baf6b9376fffb9dd82b8fb01c7db738b2ad82da06f7f1f0fa5e77ed19feec9ee5a254f36b1268ef71d966a3dfde0d7bafd16c677ff5dafddd66ecc62cbd45feafcfe9ffda31f70fb29cdec861d9dbff6b8bf : Nat)

theorem tree_5_00_zero : tree_5_00.getBit 0 = true := by decide +kernel
theorem tree_5_00_cov : allCoverOdd tree_5_00 5 11093 5545 0 = true := by decide +kernel

def tree_5_01 : Residues := (0x1b5cbfdfa2114617a2336b779e4cbdab1d244fd4686680771919de17ffd0569a6fd63fedf56b675ff9efcfae935cf1e1ff803e88fb95ea59eaf3d7d7a51b26a35513475ffa73e76f77e770efdbfbf6b5d5474eb673efdceff2a933dde46f6fe55fb5dea6adbbf3d36097dfaba6ed4871fe6f7e01a54fd14a77fafa8fdb769fdbf4e4bfbfe7e97b7fc73f0eaffdeaecda531fd2aad6e7faf12f6aa7ed6efb6e6e90f9dfbff96e327b68daf68ed5fa936de79ff6639d9b8ebf3effcdc1b7ee574fe53e9b4f98beb43cd68f196bcb9f73b7e1ff5e119978e0f4f34d1d7cf8cdb72d29e4fab679bcfaff912eb27ffe46d7f4cfce80b8fa8e79f67f36795f2c3baabe9b55fadcedfdddef648d323969b26338363da1f7f4fe1eb3a8a136ec9abd2ddeb1b329ceca3feaadeab12dfeea0d234b492bf2bfba5eff45ec4fff7ae7efabdaaeade49b9aa79af5fbfde78456e8ebfafcb2aff5c4decba3e9e4afb799fcbf562f39b7f1c5ffdeaf9358d7cedfefe7eef5038d9c7f94ecbdfdcbf39cd8f3fea6f6daf6e4dcdf4ff7f7573affadfb7ee5f1cbafdb7ffdf77f9de19d39b4fcf34b5c4afa3dadcbdf13dd7865f03cac79fe7b1e2adbff62db9f39fbcbf1a28eaa51f51623f1fbed6f8fda2fb9ffe69e1e7cd06b67febcf35de375e6ebde77f2d9f1ef6b6ffce8f6bffe6c632e37dcef8d3efd2fb79a5fefcf1c2547afa73dcd772e4e9e2ae3e3707fe83bfbefafda7bebaddddb07e2dbbf58fd4c4be7b7afafb0b6fc6f88639bfe22af9ffbedcf3966b7dd5f7fe7d7854bfad8676ffbfbdff06956337f4f5fe9ef46fbccfecff1ce96debf26b769de334778f547ddbef1fd5ebf87ffbaca6f1c29dbec0bfbf9ebdc61fa7f8ef8bee624efd49f98e4eeb69af3ed36afab16d4ddc866abd9fbf7c978da5763a2a11e5ae2df4da46fff63df3b7bbdd79ceb6f5d635affefc6d89fdf5d9576db2beabb7699fbcfcf7e65bb755f536dbaa6ebefe46d8fdffd6b1aebdb5ce7aef77b73ef1bffd896cbed1d69e215171ba96c7a4fbf7e6f55984eecada357d5b2df3d65b5dc9c67e4afdc919df47dc7f97e18ef5e7f7f40df6e50e3d94d77ff87f5eafe3df6ef8abc7b8b31ee5bb593f5eda5ce3fcdfccf7d8bde5febcbfb31aa583fef7f7fdb986d7f4a87af9ffbeaefb59a73cedf7fe7d511ff671847d8fdb437d7d7b79f48cafc6bf76d1f836eeed75f796fd7df7f705ff83b1f1d51e5c9d3bacef397d78a90e3cfdfe967b7d2fdf2c7dcefb1d318d9fff5bc5cffdb5bde3e6d3fb9ef5d9ebb1eeb3cf5ff9b582cf9e1e59ffe77d16fc7dadf7e3f11a2be2955c5163f4f7e73e76d1bff6d51e379fe78d4f03e987aef23ef4ed6f17d48eb4b3cfcb672e61ee7fbbefffb6fd74e3e9dfb7ed7fd73abbfbfcbecec9dbd6dbd95ff3c6ce73f4efef4dca7f8e6c702bddf9fdfedcfac6b27d5effe8e3fb673d1abf4fe67b7d49e5f174dec8ebfd534fd7f5c5da8879eff7ebd679567649ed5d56f57df9d7bffc8de8bfde977f53f524b4b12c15dfed2355ed55ff14dce533635eed2f564ddb2145735e1fcbfbe16f1b07319365a7132c49bdeeefedced7eab65f55770d3ea79b3f9be79c57c7405cfccbfad89fff935d227fd7cf679b57c9e52d3b6cc7cfae2cb3cbc1c7a6621ebfe1fb73be74f5a63c5acf0b5f467cb65f29fcba9dfb60ecffdf3f5c766e719bfe79edb257eadc5bd6c5b7931da7ff7ee7c25d9db7ddadf955bd23d7f9dad552fe3296cdd5effd5c3f38ffb7a5f9ff7f49cbf6fe5bb6fc57d7fb94a2fca9601fbd9fe384add9757efa41b2f3f76d595eeb7ea9fdbd89eef32553fdcefdf39b5cb8aaeb5bf7f6fdc3b9fbbdb9f397feb8b22ab15936297afaf3d5e695ea77c45f007fe1e3ceb25d7cfde7feb9b5abedff1afd965a82fffa1ee6263b8059858afc892e356f4c9e7bb5b3117a18a2117eff4eb7 : Nat)

theorem tree_5_01_zero : tree_5_01.getBit 0 = true := by decide +kernel
theorem tree_5_01_cov : allCoverOdd tree_5_01 5 11113 5555 0 = true := by decide +kernel

def tree_5_02 : Residues := (0x7663717eed9eb127dbdefecdedb6def8f6b9777ceaeb2b5d0d8fef28799fd4df6fb8b27a354ceb3fed57133ec7afade54778ff0fad9bfeefec6dfb5b7ce6bd15c4f7efdfef2fea5a507facec5f9bfd430ea27dff8af6eec7b1ddf7dff774bafbfbfcf59dbafca1de6bd513fbd2e2ed9cb4e969a736bfc1bc5e62dea38419085cfda472dde3174bb90cdb7daeffffb1dfef9fb651ff3ffd2ef9d6e6fb9df5a17bcc24d777d7be68edbffcbcf7dfcee14f79ef3e7641d8ffb61bf17a6c7c595d239f7faedd774eb066e93fdf7af96a2ffddf3da3fbbb751edfdbfff0f92ce9ed56a84de73cbf33bddef7f777cc3361233bd81775f2cb699ff0b73ffbde7fe59fbf026fdebfcda79df9f17cfd6f9de844cc27f8d3e130136fb5cf491f3a47bb4f647fbb0d6bde5adeebc6de721e6af7e0cc0cddf6fae1b6cd15f7cd23a1ffd4fb8ae33fe7779af7e533ff622f1b9cff3e6745fb2b3b33efbbfbbf68cc5d777be892b93ee3adf3f4ead6baddb7b655776d3e4aeae5c35dfdcf6967fc5b29e35fc6b2b3cfcb6bb7d4de89bb3d31fd0b9a7bdbeb55fb932f1f70ffa7139ed9fb1ef3731a3f4c5f73fde13f6aedd365ecfae528534fabda9eced00ed3ebf823d610bdafef8d2cfa5731eff859ac1fa7faea2eeedf0666992b0df9d3ce4eafe0cf55fdedf8ff9c56f9db63db5f6c14edca71eedbb73bfcafa9a7f8c5d8ccff1fbc7ef4d757f6b72b7a67f79ff7dc570725ee25dfa3ebf7ccff7ef9f5dca99bdfe990effb7be83aafa5d985046953ebeedbffc75d74db9fffffff5ad6fdfe63fffbd7ef747bffa8aafaf873e713fac7dda91ed2f15ac61ef53f24bbef408acef3ec32aa03affbc7b5f41cabf9f7f4e78d75ad7997a5de7e04e49cd6bef4735d7c9c85f26d5beb8a2f3099699e5efedb16e66e9c6076bff7f74d5feae9b72cdf89fd7b4b9f074562c7d47d356fe11dc6f6197b4a4d1b5366cad8b252de986f63b887f6acbe2be346a2e0f9d2debf91fb34ed9757fab2efeffd6e0639766768db7f7a7996990cf451d7dab64fa1393ebace2f7d6b3927207e7ba5e99eb5aeb1e72fef9fd5382fade3dff5c0554c37cf735102f7dd24fcaf78635a8f4b7895bbe35fc8e7ce1f5f5515ffde2ef7ebdfffc67fbf6b5afffffff9db2ebae3ffdb77d7ca9620a19ba5f55c17dedff70997fbd9953baf9f7eff33efd7c5fba477a4e0ea3beff9efe65ed4ed6feaeb2f7e3df8ff331ba31fe595f53fdceddb778e53b72836fadbc6db9f6a39ff1fb7bfaaf307f57273cb9fb0d4996660fb7774575fe5f8359a1ff78cea5f34b1f7f5bd086bc41fd7cb700b73795bd5f2ca14a75f37a6cbb756fc87bfcefa32fc58cecf78df9b79c8e5ff0ef8f4c9dfaad7dbde59d0bf8cbcdd917b2bedd6d3f3cd4d63fac794da3fe696f3bfbac3a757527cb6eeaa6dedbb5d6b572fcfb5c77c9d4917deeeba3316fddfddf7ccdcd4dfa2e67cff39d8f446ffcca7ef59eee7fcc751df2bff85c4b3efa8b36d875f6fbb303307ef56784e7b63d77b5a7bd6b0ddfe26f2dde25cf892f3adf6c80c87cb1fe4332217b9f6bf3e8f9fb9e5b3fd7bf640fdf9a7fe7bdffced0ff996d34faee81bdcc486cc33eeefef7bbdccfd3ce7b2156ab797349f0fffdbfb78aedddfc5bcfbbff4569f5efbfc97660d72eebb75fef9c4ba9a3e365e8fd86dff1b826e7cf79ef28773fbef3d3ffdb7167debeeeb2433de85afb9df676b9f74bffcff8a6df9f7fb8dffff75bedb309dd2e8c7bb4e25bf3a109821c57b467a3d83fd6ce596972d39b7474bdfc8abd67b853f5db9af3fdfdf5d2eeffbefbb8de3776f51ffbe4570c2bfd9fa3735fe0a5a57f4f7fbf7ef23a8bd673edadfb637f77fd9b5f0ff1ee2a7b5f5e37cc8eab7fcd732ac5e4d1df6fb2bf99e14f7f1b0bad4d7573eee9d6f1f7b6db7b37f7bdbe48d79b77e8ec66f : Nat)

theorem tree_5_02_zero : tree_5_02.getBit 0 = true := by decide +kernel
theorem tree_5_02_cov : allCoverOdd tree_5_02 5 11047 5522 0 = true := by decide +kernel

def tree_5_03 : Residues := (0x83fbe9ff746b579f8ff62dbe96fc13a59eef65cfab5bbaf33978bdc2bb206761fef2db2bdc9b3fdbdfdf5f9759def76fad1df4c4ff3adffb5b66bfffb1bdbf76c6c5cde6fee97ecb710a7e1f6dfdb8f77b65b854eefe7badffffbf6f3d6f6d9464648c4feaefddbdfdbbb9d27ace43cb7b45f5ff3bdfdcbcdbf00e91e777d6362c97defcbfedab7b30ae66d9c7ebbc7c36ebf4e7d9ccbfd39dbf2a949632f5b7dffc7ee77b25ac1ba3affded743dc76c71bf74e8cc7799c663fbdb7a43f99bdd5cfdbaced6545fd9e57a73ef40de177fdddeb1c7bd3f4ce0f9ab8bbefdfeffebb714b1f631fdddce54b7abf8febe87dcb9c90cf4d4e692b76f23a3fd42ffb64bf47fbfd8faf6b54d98ebb31b3df72f462954ff8fad277fdf55ddbfce3d7dfbed85fa4f8fd9ebadde7e7a5fb1f5acfdcd836fb86d7a0abfcfec3b7fe3c97cf773711dc5d1ae4e6e8eaffcd47327a0cb5b76aa364fff6fd577ecaeaafbb9d6da047ee4f59bbaf4ffd2ece7e5a7ffe1df79eab9b2d5be6ebf4edca7bdf77c56ae4add39fef6ef56affcdfe98d5fe8d4c7758d87b96cfbefe1429dfecf01a4efd43dc8efb9eff5ff07b8e79fdba9b7debbdcac10e33ee4fefc3e21dafef975661fffad8d617ec4ae7e05db5db76333b3a986cdb055af38bfafe4ffedd8a539e4dbe9126cb5fb7fb38f35a75f73f3fb3764b448ffdbcbfdf3eb2187d911cafff8fb1ffffdeb6dd6c80fee16793fec9cb48bdfb4da5b43fbb555c928f6f8df544ea9f86fea2bfab9de8fac0e7b23b4295c5deaabafb7658deb12d4f97d99fdaa153ac6fb139fee7fbd3efa88acf44394c7b3afa4aec79afc3ffc2b5f4f78abb1af9b97bcff024f97f2ea0d7b73bd37ebfdd3d37fa257ddfdffe2fae2b7f3fdddc5d38ef3f7e3cdbfee9fc6c468da57bf7d42e7e7d1f8a6bfa7e5ef7f72b5f75f9545eefbf9efbdea9bb37b3af7cdd5b3df8b8dbf3d6c772e65bf699d3b8daf3f6c747ef36aecfbd737b37655ef7de7f7dde8aa7ebbeb53bfbde9f97f5947e2f9f9d0afbf7a96c588d8fe5dff6cf1fbf3dc72e8eeeff3fb51d7d1ffefeefa917fb2f2eff5fb2f73b7ac15d3fa7c903fcf7a767d637547bcbeb50fff0fd678dd497d7378ca708bcd4457df2f7f9dfe7237d8d72a156fe66fa7cad235ec69bb7d7555ee8ea50b71379c0d7c5ee757f515fd87e55c8abec7dbc524eaab77f0b696cb7ef44b4e4dff279a1dfc04daedb5effffe37c7ffd4e226f86135f3eff4f6ffc48b49bb37f3f3beb96b3c737fb7eb4d9225f6c9e72946edffc9fd7f473d6a836cd865737331bb6eb6e81f9d48dfa1ac6d7ffe19aba7dfd6e11f0fdfc9df31c20d4ef75efb6576fe79c7783febfde77dc4ef0afdc9603cdfee50a1fdf7cda7786c6bb8cac5feac65fecffd5abddbdfe72ed49d5a8fbbef794edcbf5d9f6ad36755e7bee1fff969f9cdd2ffcbd7766bc9df8816dae777d55d4dfbaafdbffc9b155bb6b4c179338acffd5c5d9c9d62e8ee23b3bbcfa4f1ffb70dfcff5417ad877db06cefcd6be37e979f9eed75e6fc7c97e86df7efaf1cff6eeabeffb92d7c7fcaa518bd3bef363375c66cab5bd7c6ff7f8bf49b7fd0aff1713dbb5259cacbcc24e74ef85f5fc7f57b4a9ceeefe31be34a3b75ffdfefdf747567c1ccbf2f78e35eeeffba1ec0bdf397a9e6fe8a9adcd76fceaef667f097b6f7f198e67b8cc5cbbf638db8ef0badeffd71760d6937b9df8ffefb6bd31a4a553f6e72ff4ce6f9cbf5db0f8f75f8e6d99d4337b56dff4fdefa4d1b1afbb9e25c03f6cf4efef73febe8b7b4f09cd792e7776fef6efdd5fc8c49898a6dbdaf3dbf7fffed779fddca8769b7bbc76fedbe1f9423b4dfa5dfd9ece8d8dbbf6f637fff59b6b7fed73fc8cbee2d7dbbdee6ba7ebefef6ff364ef536d3dfe1b9813750ef47a733d776b57ce9bdde69720fda5f6d1bfc7e7ab58bbfe5f7f05 : Nat)

theorem tree_5_03_zero : tree_5_03.getBit 0 = true := by decide +kernel
theorem tree_5_03_cov : allCoverOdd tree_5_03 5 11117 5557 0 = true := by decide +kernel

def tree_5_04 : Residues := (0x1fd6ff3e4f23365a0cdcd1daeedfe5fb14c6e0d568a7b5b8b77b21aefed273f14bdd05e86ee6b49afccd7f75cebdbf7b9227b770f4ceb9abfa32f74a7febaf3c7779e9d7bd38bfc391f459815d835ed62fc99b0d57eba4a8febdaf0c6cb1e3f6facf2ff6da350efefd3a31d46ddbd5e395bfdb5b7587447b9fafefabff735f5f63f8c8fa868a7cd7b3caf4eb945f2bbb2ff57aaefb7fd16669f1fe36bcfaf72d76cdec67a3cee3ed3baf97fe8def8573a97beab1c9b70be5d37e10cf70b9de4d937b91f15dcb3e60fd77ae3f679fbf67757cdffe940fdb39d9afc7b2eaff79dff7f274ac7f2474daffb7a0d8eedbc276feed808f771cd0b635af3520bf3cc8c76928f97c8aeffcf5f65f5ffefdf4e7526dbfef9c6f1d265ea5fcf2ae57b55ff7f7ddfebf42af9f6f5e6c5d2f3a435baae7ef7c5fb55af7bf9b773ab19e2aeedeceec98a9eb6feefda4ff8c55e7f8dd7bf8ff9fcc7f1cd9f5ac5b770c9e5e27295a6607f3bd6fff637f9bfffec95ec79dbdcfeeb37d756ef6aff9bef371fef09d7aaffbd0ac13dfaece47be564a0dffd185eff9fc6bc4bebfe57fe747d34dddbded1661d3f5db72ff2bf6ef7de1efbbfb8f7afb4ff51644af5d759b91a79a0b8f64c1bf6ddf6f8abb0e5cdfee47dd7eefff9fe50c2e9fbfa87bfdddf49ee4935ffd50a6f93df52fa74fecfe7f3d087c1bedfebdf35f5dbfbee3f7bb4ec7afef95b0dff779ff94fadb4eb5fbbe163a2ff3370bcdcef7d49636fe6eff563dbbc898e3faf66bed7bfbd5ff1d82cff7dfff4b3653ffffe5f41d56f8d84eec71cb5f192f877afd6dbae9f4a4f516fe7e7562ff743b5a546fb5ef65b78f9f27f6cf66e7bdd3ffff99edbc332e994d2df99b7fe8cf3ff597f98dc5bfde1fe64d9fdbf3527aecf39469d69ae97ff050e0bef5e3d7e7cf7b0e046fbe096dd67fdb9f5bb9fb86bfcdfcbd4bbfa36fe9ffe598f5f9a959faf19a7ff97f6c5fdd2bd3fb3fd61df9ddaf9dbfe6bb6907df62070def3e7ebc7af7d070a0ffe97596b9629cf375e4acfdbf9b267f87bfda3b19fe9affcf317fed99fb4b29974cc3db799ffffcbbde766f36fe4f9f1eda6f7adf62a5adc2eff46ae7e7f68af252f975db6bf5ee1f498fad38e37721b1f6ab82fa7ffffca6cd2fffbeff341b8ffabdfdeb7d66f5fc71913ddbc6aff767f6c692bef73b3d0eccff45c687ddfad72db5f29ff9eeffb0da9f7f5e372ddefc77dfdbafacfbd7fb7d83e10bcfe7f37f2e5f4afbc9f650abffac927792fbbbfde15fdf97430a7f9fff77ebbe277fb3a70dd51f6fbb6fd8326f1d059e589d9aebaf52268aff2df5ef1dfddf787bef76fd4ff4edbafcb8668b7bdbbb2cbe2e7fea7fd7d23d63f9ff7a18bffb0526a7de27375fbc8350bdff55eb90f7f8ecf7d9ff56f76aebecd77f3bdb9e37a937fffd9fec6fff6bdcfe0665a94e47a7930eeda35af9b38fe33f9ff1fdebb1fe7aa31ff25bf77f6d7951937737b7754798d5ceed9fdef5aadfa3ef7e755dac25cf4ba367af6f9f542fd7fbbefeffaadea754f3fa57a64b8f639f7fdb64ae72fbf7ffafa6faf3ff7513e9f1496e3133cfd04acf5ac6d0b38eef101b77f6e43db771b05edff5b2e24fe352e4feffb9eff574de3f59b9cdbf0297ffb3eaee6fdf9e6fc75eebf067cd3ba8f89dec9b27b9d0ef3087ecba7d0ed938d57de95cea1f7b17fe9f5dcb7c773c5e637b36eb4ef5f3d6c7f8f96668bfedf755eaff4ddd4fa29d72f53cdeb3e51615f131fc6fafaceffd5f7f5f9de22e1aedadbfda9c7abdbb62b8c5cbf7f70ac5b6ff4f35f6fc78d3630f5bd7f1525d7eab0d993f46b7ac1ba819a2f89c3fd1cbdeb979eee3cf5d7fe52ef4c5fd59d732f0eede449defdbd73aefeb33f592d677617a0bbd28fce4b7f7584deed1dade516ab076328dfa7fb775b8b3b305a6cc4f27cff6bf9 : Nat)

theorem tree_5_04_zero : tree_5_04.getBit 0 = true := by decide +kernel
theorem tree_5_04_cov : allCoverOdd tree_5_04 5 11003 5500 0 = true := by decide +kernel

def tree_5_05 : Residues := (0x76f10d9bdd7ee57ce5df9ad258f59d8f4fb311c0d17f3860ff72da7fdc5552bef36d6afeefc4fa9ff3b7feebf777ddf7201ff79ff8dd99359edbf7737df55d3c2f59d5afd7ce6ee73f89e6acef145dfd055f8662a7af9a20b7dff99d6f47f667fdf2d9d9e2f73d7d097c7edbe95deadb3c0e7e6f951ffe5fdd3fdb3f5dca9572fd17d70f56fdeebf27b3241fe71a3fdff3d57bf7cdb3311e7ffbfbafd7be3fe01fa6fb3b7dcfeaf843f3b7a597bdfbbb2a97dfed2fb4fb0f9d0f7fef5e3bda77f73d9ffc35a27e4efa370bc1d5b2de979f3fd5bfc2b9fa1effa6bb12863bdcf7f3d49ffca8a3f6a6fef83cbbeb36bb2fcea7c86fc7e471bf927bfd69bb22e87dedfeefaf3ad9b7eb697ebdbfe977dc4fb3d5cafe7b5ad71fa0fd17fdf65d75fa0e5e53953ff0fd2735d71def2de3fa7bdf9fac7cbe2d75589e87619e1f7fe66d5fafffe443726fb7ef7efd7fd795eed61ed54e751e5f9beeddf9f6b9dee7f333ce4ff9bbb0e9e3fa36fab7f7388ffb61636f59cdfda1bb7fdd5fc6de9ed77fdb9bdef52bf1ba845ef98350df9fb76d61b77b40b3ee0edbfec2fbf96f8ffeb55fcb5ff963fff7fddc367dd3e3c8ffbd2727ddaa48794d974fce2d38ab62febfed8778cc6bfc16c64deb3d9fbb9eb47eff06df8e5a2d657392998fdf662eeffcfa5932c5bf765d95afebfeeeddfebf1afdbddaf97cec7ebff3f96fdbffb5dfdff7caf8eec696e57f166cddc5bf5f5a6f4f5b7ac76afd9dbdf398b5bd5ecdd4ead3eb69fb2f23a6556edd38ab1385dd79e4b667ff3fce35dfbf7965fff706e6b33b121d253dd1b915cbc750267ff6a67ee17f3f6e2a61a7d53f1915ead969e675db4f06b55f3dbf667c5a3284fabbfcc25cfdf6ce2c9d7ed46bd2105b075f7c6eda54944fda95e9f7bf3cf59c65765fd3ede5016ffb12be7cadfb59e3aa38beffdff6f5d8ca395e79a27e5e8d9ee5fb5ff8afd5b0af8e71f50dabf51ffadfa779b17a7e459e7a9c531baf6ffbff7d1c55c79adfb53e7d48dff680a7b7cbfa6ea639af3cfdef97a95bf2292a5b763efae0da084bd62b7eb934736fbf3a433fdd5f214c5a3e66fdbcfaad60f2dbae67969b57a898fcabe5865476fcfe877e656ffe640ae3d3a89d8bbca4b848dccd6760efffa69efdfbac73fcffe66d279ebba1c8d51cbb76aa65c4f4df96d7cb572bb37abdad19cfbdb9bf56e35edaf2f65afafda3bb3668fea76963771f53effbfbadffdbf69fcffd7e373e9f5bbdbf58fd7fbb777fd7f5a9ba6efda34c9a5f3ff77466fbf19949cea6b45a71fb60ff7e2d79ddf9bcd7b263683fd6331ee1b7fd7f46d51cb473f2e9b29e1255bbe4e4bdff13c7cbbe6c3bbfefffc69ffad3faad7ff1f69fdf437fdb7077cd02deed86b6edf9fb0ac19f7a215d8fd4af7bd9dbfeeb797b63fabbfedd85bfb39af6c686dff11cefed5f6c5fc7970ddd9ff273cccfe77b9d6f9fbb77d9fa78ae72ab786b77a9ebfebf7ef7edf64ec227fff5fab667fef87986e1791aaeb47d3e35f9fbde5fc7b4f7b8ebace4bf0ffca9ca7a705faeba6fbfe8bf05f8eb5ade7f53abcdf23bee97fdbd7e96d7ed9b5cf5f77fb7be1744dd96bfde49fd8e27e3f613e573f4dd6cd7dd3c1f7f656fc5153ff92bcfef3bdc6148dd65ff785f9d43fdabfcf9e97b4dab83d0ec5f727e45ac3ff9bcefee5bdc7af7fef0b9f0df2df4b7fbe954dddfbde9a5edcfc21f57f3bedcdf65f807fc7debf5dfdffe788ccdb3efdeabcffbfc58e7f824cde4fd77bf6af0ebe8bf4ea953bafcdbfcbbfa7ff8a9f67e703cdb57ba97db7e3e90bebcef479b9b4fbfe66fe2f6b99ffbed0459f5e54661faa0bfba28f7356791fce77673ebf5ab9af43cbaafbeceefdb79ac99bb1ff9eff804efbbeeefd77fedcff95f23f77f56b6cf7d4aaa3bfe5b4eff061cfe8b0388cdf2f1b9af1a4b59fba73ea77ebbd9b08f6f : Nat)

theorem tree_5_05_zero : tree_5_05.getBit 0 = true := by decide +kernel
theorem tree_5_05_cov : allCoverOdd tree_5_05 5 11087 5542 0 = true := by decide +kernel

def tree_5_06 : Residues := (0x6fdf7ad7fd0befffe3fc9c59ed2d8feb2777fade6567b9fd8ded7e4ef13fdfffff7ed5dcd9775de6e3755fee849ddfce07d9cfbd3f5219ddbf7b58afdf672add4ad2deee36bdfc38eb93b4c2cda6abf6a78d76d7aefffbfbbecaa7cf66683fcfa67ddf54e7a5fb7a03d6f7ff9ef8b4d72edcf763f7af9fef1babb0eff4fffe3dafac115d3bd7f5b5aa6f3fa5be4bb1fdbcbcd8eb7d2fa45d77abe4996fdcf9b601d568e32dd7a4bef5dbef725f7efd8efff6ffbfed67bfeaaeb66de9fe7a5f5da5151fd55de665d7feb17f55670fe576cdd40e1eb66eaf39dfeeb5ebfbe76fa7d9faa0445faf1807dadfaffe345dfdbb93eb8d9b4eb498bbbaad3b1fd766d3efd4561fbbc91b2f19ad5f1ee593aaeddcbbb9b698795efcfa71923fab64ceeffbd03fbfeffee2372e8ef7d1656ade59f766377bde8ffb29915afe64fa63d15c3bc8f7ca7b8edad6c123777e3aaff70ed50d6367cbf4eff491beeb7974ee0e2f99df7af3d7f2f8fe5cffbb64ef9faf7a1e9757ffbf794eda7eef96bae95fdbfc471ba7ffdec8bebce35db1ed16d21e957df62bfdcf502ed533fbd39437e6fef87fdb1ec5f9855cbcd7f396fa9832dda7c66fcb75375e38decf3ee72f4dc197b6cf6fefdf7ead73ad5ce3bdedfdbeaaafddc8fd3d552e97fbbf5abdee63f17c3c2af3d50226bf77fdb106ee7f2f71f77ecaf5f6edafa31877c1b7636ef7fefe8fed05777fbf8f7ff9fb8606780fa74b7608fd6a633fc89dc7a30cd5ed9ef486725774f6b96eff9bbbb6376ea9d57a4973fdadf7ae356e4fbdf6af4dd7fbedffefc30f9f73dd5ff7f8104758d7dffb7e497f0f9a3fc94f93efb693d99fdaf9ebd04fbbeae073effabff9abc9d33e48de6fdae6bbbd39efb7377bc66ffd7a7badecefae3dfbaace9777facc2facbbbb2555c7d633ff23795e6abee9fa67f95b6ba9e596e7c5e069af47bd83ccfb6f7cdbedba267ee7623fc46e77e645db7db3ef6df33c1bde2f59607a3e769a795d6da9fe65f977d567a9ec4ffcc6be3aaa4dddd35f4335feee97355dfbc75f737b5de5ebff663deecedf79cbddd675bf67b127ccb93d59ffd5ff7ce0757ddf20bd79f5bf99bc96df7c9f293fc59f0fe927edffbeb1ae2081feffabbcef9f0c3f7ffb7dfebb2f56fbdf276ac75efb5bfce925eab9576ec6dddd9ff769d6f2eea4e612f79b7ab30c5e3b913fcc656bf106ed2e5f01e6061df9ffef1fdfeeea0b7f17f7fef76c6ed83ee18c5f5b76faf537eef8ef4fe77608dbfeefd6440abcf543c3e8fc677bd5afddfe974aabcbf13bbf5557dbfb7bdc73ab5ceb57efbf7f6f36de983b2f4e77cf37b1c7aecaed3f663e5bb4c195f69cfeb3d3aa19fa378dbfe1f7f67ec29cbdfccab740af3bfd46fbea9784b68b78dbac73d7d137bffe5d8e23fdbfa975d69f77e5b729efdffeae9785ef5f9f726ddff3a7f1f4febcf5efb99f470772e9ed77d892ff72fd3e6c6b0ab70eff55c7eeec4836b5b71de53ef13dc3a8bc65f267f5a8994dff17bdeec66ef9a7b56a68bef7174ec477ff7fdfc0bdff77326d5fc498e5f3f7a9e196d9ddd3bb755c9a778fab598f4d893ddf86a2bf7cb66ebf8dcb55ddd192d72d9b1d7c9ddbfba2c7ff5fb5be018f5fa22055f9be5f6e7dfd7ad77fb9cf5766d78702bb36ea7f0e6aafe8d7feba667baabf8a8a5bafa5e7f97b66d7557fde6b7fdff6fff71bf7efa4ef7dbaf7d25ebb4c716ab806d9f3bf69927d5eeba25f4bed71b3d3dbf8dd27da5fcf655adafebdcba8835f5bc7fff2ff70dd5d8f7f9f5efc6ef3b74eb2d1f79ffef6bc05edfa5e72afbbe65f3fc1666f3e5537ddfdfff75eb6eb1e56fd565b3432dc9d71c3fbd6c777b4b52bb54e6fbf51adefdbb984afcbdf39be073fbb92177faaec767baee9b3bab7efffffbfc8f727eb7b1bf9de6a67b5feee4d7f1b4b79a393fc7fff7d0bfeb5efbf7 : Nat)

theorem tree_5_06_zero : tree_5_06.getBit 0 = true := by decide +kernel
theorem tree_5_06_cov : allCoverOdd tree_5_06 5 11083 5540 0 = true := by decide +kernel

def tree_5_07 : Residues := (0x6b304e94ff2fdbe494c068b72fef1ffb86d8ed9cb2bef8c8d55edaf7cf9ddaf0aad2e75d9df956524dba4dbdc3e3ebbcfb7f48653b2df4fd7c7ebddbdb5aaafc743adb6c7b2f1d1d6787cdb67da12c8d6f767254f3e8d9fd2e3bfc9cb374e6f91fdad4e3dfdf7ff9a3f2afe2d6e7a1bd2f5afe42d67cd5ea348ec5cf54caddf0a5c5f8debf7c728f7cebe781fdf845c1a8fbbd1a13e8f5a7faecc177b6def7b7a7e3d6dbf9e6b20d56b3cf6ddf1c8cebfeff9fff6cef72e54fad76af568ff7f7cdb04fef94f8f5ae8d9e66f73faa8cfbc557ed75f7a3fc58af4cdd57b6e75931bff6bfcce478bbcc337e4dff38f5ea772fbf97def344f4f77ff52f57af9e86ff7a9fbbbe2c6eddb862ef971de90bee1f6e7b5be9be6b7eba6e7de87f1fd5097bcd94eec6f9adbecfb7d7d9bbb4be7bfdac744cd8d04c72f705fde68ff65fdabaffff6fdcf5f196f7fefb17b435af0b8bb240cd3fde3ffdb77871cb6239feb52bf5f2dbf44ef4b67bfc86afbc6e9813556af2d8c757beff7e875e7a79eef7ffbddffddefbbeb916aa0b313d6f9fccf6d45d63bc051f8dce5f2efb5f597d8fccd9dedefe6ad272a7fb55dfbc7cd6f3fbffab2bfc33e2a7fb6df8c761be39b27aee3be537e7d777ac8e7b7fdff60fd75e4a9637cacd7b7cceffbbf836ed8d0f93e2c9ce5664edbdeea3b36ecc21797bddbfbdeff4dd6e1ed1fc8d77d7176e3a72bfda7ed7dfffeff0e017ebe7d6beddbe1be15facbf33ff2ffecbcbbfe1bffeff7627fea7f75bfdca3ce899ce571de3ac5adbb3b727abbdbb833f5cf6b518dc5b3d82573ec3778c9f5e7127b9d3ef3f42f1cff709fd2c99db4f3b99b6faeff29d66feb43e276bb1ccbdd62a7a5c5dfa5bc7773dfbf97d4e7af4af50f4777faefccbcb770a615d3c77f7bb6d6b3ffdb7dcbaf977916e0ef39fa4bfe99d75d7578ef62fa779df7a3feef8f5f93a363b71ee7db5ef9bfd9f7adbe778edc6c5c9faf1f77fc5efb9ee5f46f71eaebaeb997fd25f9cf707689ee9f5d3bedbffcd6b6ddefee3cba8650eed3d33f75feee2f0af52f5e72be9fdfbceee3da5fba3a5e546bbd338dd6e47c2d7f66b94ff75f6d99dcf2db9934bf90eff38f42fcf7cb9de48e7af931eec37cea41bcda3b18ad6f3afcc1ddbdd5e4edcddb5a35c7b8ea7399173c53bfdaefe57fe46eff7ffd87fdd3d37ff4ffccfd35fa87d87dbb7d6be7d7e8070ff7fffbeb7e5bfd4e5c76e8ebeeb13f8b7876bb2ff7bdfdbbde9e843376cdc577bdb7266a739347c9f0b1b76c1fddff733edeb353ec69527aebf06ffbfede7135eeebe7eca7dc775e4d9c7d86e31fb6dfe547cc3fd4d5ffdfcf6b3e3dfbaadfe54e4b567f7b7b9b33f1be9afadf74fa73b1f8a03dc6ba2b6f33f9f6bc8cd055689d7ddf7bbffbbdffef779e5e7ae17eff7deae31b4f56aac819763df5613fde6d2f722fdb4fafd4ad7f9c46d38e1eedbffc7bfcb3024dd1d0f5ac2de8df7fef698faf3bf6ffff5d5bfa6ff167bfa0ef4e320b1b322e35bfde7d2ddd9bebedf37db59f637729b3de90abf8fe17be765d7ed67d97dade76f877d097b8e9f7461dbb76347dddf95eff6179f5eaf4affeef2f22cf7be9fdf4ee57af1cffb27ecc33dd1e2733fd6ffd8c9ae76deabb32f51a3fc5efaeb7eaa3df3155fcef6679b175af1f29f7f20db3efeff16af56eb5f2a74ef736fff9ff7fd73138fbb6f3cd6ab04d679fdb6bc7e5edef7b6dee83375fe5af17c858bddf1583a21fbf81e7d73ef14e3efd7b1fa3a50fbb532af3a3712c57ab3e6b427f5af4bd85e76b47f54fc59ffefbfbc72b5bf89f672ecd393fdc74bf9b17cf2a4e6ef6b13485be6db3e1e6b8b8f4de36db5c2e3f555adbdbbd7e3ebf2fb4dca612fedf3dd7c7c3bdb25db24a6a9fb9bae74b550f5bb9f3ef5b7aab131f7d4d39b71b61dff8f7f4ed16032927dbf4ff29720cd7 : Nat)

theorem tree_5_07_zero : tree_5_07.getBit 0 = true := by decide +kernel
theorem tree_5_07_cov : allCoverOdd tree_5_07 5 11059 5528 0 = true := by decide +kernel

def tree_5_08 : Residues := (0x61dbc3fd9ccddb3fcb89fffe17376cbb9f88550cfb624f389f5be8b10a7671b2f1b850f5747fc3a287aa263ebfb37bdb8dc26fefbf57ebc1e3effd577e65ebde777f757f3ea26bade6c29e0f7f1ff2f43f16e9d623c74ef6e1f9ece5ff11fe3d6c77dbbadf712ebd75593f7f0a34733bfe17d3e91a307f379cb53efba9786b1d5dbe3f3877eefdff9a4c3eaabbfeef9afb8dbc9ee2281fdc6a8e3d999f6fa4b5f2569df5dff6fee13c9cff2afb5fdcae5fc4d77ff1446cd3e98f73c5b6bfcf8f71f247d6ebb3c78e3ffffb47fbe2d5175fe716f688ec75e7fc9578fcb6bcd77676efbfab0e379f114fcebacfbbdf968cf1efefbb4d69f432b8e64d57edb67a56f173ff4dbbf9e39e5d9f59d6dbecd4fe72a1bfd339f7ffe3fff9f0b576fed8e67ddf4e7bda7bcf75f7170ecf3eebfdcd7687d792f9fd93b96ba4b9bfcc1f76d8a7e63fff53e73d4fadabfe93793f3bd95edf373ff3ff576c8cdebbe2ee267daeb5d7ff62cbcee2fef1af964f0d4f6efb907aafd5f177bd9e6e76eefaeae7bf57dd0fb9aeb6bde315cc1ddfbd39fcdfcf7f595f377766f57b45ddf7cf6bf37effeeaeef272f549737d9fb27c56a91e6ec7763bf27b7fecbbccbb2d661fb1f44edbfce255d1d5d6ad137efeddebbcf3c3383544aebffbbe9ee99df5059bf6fa06b1bdb75cd2efe5fafe2f5f7ed8b3b2dfa072f3f3effff3e8fb9eaebddfed9f5ed7e457abf36f337fa59fd9bfe57a4edff9c1ebfbc3dbd77f26e64e97b6717b7dffdfd19c66af51d75fbcfffe3bebdf4ed7a83fd6d3fe78c1fc4b34badc66f5f2fcff97d4ffb8717b9fb1dfdaebec5da0bf8fcfb1e6f74c66c35ff2716e57ecbd637dcd2f227b9cce6d81658fd5645a37ad4f7bb0f7919315bfb7fbef662a68f1cfaf7f1b7b5e4f7c117ad53dce79bb6f2afa33b5c7a13a7deee97cbdefba37cb1ee2d7a7ddeff3726a3df2aeee2f76cf23732fcd99b3f4cec4f36ef477754fbc564ecff7bbe5eb4778d3ec5df7bd3e9777be5c85e3adcc5f54f6dd9e73bcab5e883ef27aded8fef5f38f165466f7dfedfda8c989ef0ddef2b5ec5a26abf1a681b67339de44f4b3bec6bd37ea768e4ffac36632ef678df3f1fd05ba37d75bfb8df9de8e1dff2be9ff3f4faf663b5d2cd23f831e7fcb6bfc15eb72fbd7dc7fff3dfaeb8af566398bfbffbede8e6de9726764feebdbc3dfd7839ffb725ea7fd9bf9a5feccf6cfd5ea27eb7af9b7fbbd7579df17cffff7cfcf4e05fb4dcd1b7efaf47f5fa7f74b3aedbd8d605f6fd9a0afb997797ddffd7522ac1cc3cf3dd7bb7f7ec8b56bab8baa473fdb722f8df866b4dd33dd37fede4fdc6ee37678956a3e4df9bece92af4e4f77577ff7ecfd6f3efbba2deaf66eeecfa9afef3fb3f9cbdfbb833a8c7bd6d759df0bbeafde7575f776e7679bdee8fabf55e09df76f2b0f269f58f7f4773d346ffebad75be647747dd7b3136eaffcffcecfb7a9bdcfc9ec97fd5b5f2bce7cafffc67e51b6ef833fd9d25d69dc9bf9f49ebe16eb3bfd77cf370e8efaef3de5bde72fbbe671b7f6ead0f9fffc7ffef9ccbfd854e7f2b37db6b9af9ba79c79fddb2ffce8f6a5e6db7eab2671d4c2f96b2ddf7f78f3169fbddf35d73f288f9ec70d5fdf76e6eeb3d6d3f1ea93fe7ae37116f68e7fae8ab47dfe2dffffc71e3cdd76be24f8ef1f3fd6da3cef197cb36228ffeeb23fa753bfadf54ff393c877f6ffbafb96a4fad25f6f999bc71563bf81447793db1df59f77fdd557c3259ffbf77ee1cfc7dbab8d61e95df7cad39ecfe0c5897cbe87fdcce2c50fefc9aaebd748efb5ddbee36bc7f88ffa7379f876f72e3c46b9768fc2f4ff8fef0794367b5d6457cfeaefeee7bd7a67eeabff7c783d7eafdf7f643b1dbdecdfd7c6455e145c3fe2eaf0a1d8f4d8e6e508d17daf91cf246df30aa11f9dd36ece87fff91d3fcdbb339bfc3db87 : Nat)

theorem tree_5_08_zero : tree_5_08.getBit 0 = true := by decide +kernel
theorem tree_5_08_cov : allCoverOdd tree_5_08 5 11071 5534 0 = true := by decide +kernel

def tree_5_09 : Residues := (0x1f6ff2f79d2cafffcebb6efea322ef321fb9fa7cecdad536f8cbcfda2e6931d263fcecbb4dab5d9fa7abc7ff6fc77987757777eace0f16f0fe766ff4f2ffeb21cedbb6e4eeef71a3fabb34c95c563df014ecaa89ccaf5880d95eef8ffff98bde74de3b6fd4994e13b645fcfdbdf69db9edfff3f992bddb5f267ae9f903feb58ab6ae97c769a2fc7cfffecffbf5439fb8aeefdff6d5bfb74fbd630f3f4cc9b1ffbe65fff7675af386fccbf4c6fe393d95bfa34f537a23aff191dad66eac62bcdff42b6e4e84ca2966ed3ddcd17d7efab55b667554dfeb6fff3c93cfb7dc52ecfbbad7fd79d555b7feff4cf771bfe1a7f3487ebe33e7df386e77595e47ee833d1fdc15e35fef7ebf6688b7b9799e74fffb0c8efe295ddcf3db38cf9f37a80b46ceec1c78eb1df7d8f29e70beb1f3e9d8efbd5731877e2d975c9b23ff7937f56b47ebd6dd7d6fce8eaaeb74e95fffbb3ffc1847bfcd3ec94bd7b46b9bd7fe7ffb777b7fdbef85f8ad3f598ffeea593c8d16f8cf5f1ed6d52ffd9bdafdfcaddecab6d95ff36ffe13c43f7d8d8e9953b5727bdd9f6bb6f3be4e77e37bffdbb7ccfbf6ffb7c69bfeedbd4076791b7fe877d093d6bb2360d9991ff7f5e47efffbf504eb3d9fedfeef1b74059958334f62de2595795fc1e3cf650ebed4c6c6f68e4a63573ec75fc33dffef9effdb9dd47ef8eb4258ffbfcf2fb5bfbd53dccf83ee3e8b1858668ff7fef5f14879bcd5dde4fedfff894f3eb9fdbf5667ff29bdbe7fbf7a6bbabffaa46fdd4dab31a31d8f50f56b5f9feeecfdddfdf2ff856fbe5d4f7bd2fdf6cbf72176f7be7bda38f96f763fbf88c6c8ee5ff97e55dc48cfcfef51bc73db677feeceac90b33166e05bb5679dc4a0ed5216fe61bddec5f7d0f43b3e65aef5affd34db482a4a57da57e8c6f273a7d3eff5e56fb713f3def76d779cb6e6b6d51e3cfc7de7befd55ab089fbf7fd82fb3eeeb8fcfc75ddf37d06ffbf7e44356aafdf79ef8fcf1e2adb59db4e7badbbdef3f23b7da9ebfdf2f97393d8c5fa96fa949504b6cb2ffd6bdd699f370bc2fbe8deef619fda12adc148ee79ab7681d9a333424d5cddffb9b6f38f62bdfcfcc48eea9fa7fe9dc4d8c47f7f1bbda7c716f79f7bdba13bf4dbefd2f7bcae9f7da87fd3efeeefcdddfe7eb5abc2bc6e3163356caefd8957ff577597bf7f9f6f653ff99abf6fe75f3ca47ffedfc9eeeacf6784a3ebdffbfc598686345f1df07ccef2af7f6b7d3cff7fc690b5c7df8aee76ffde7dffef30feb8df3ab1949c5bd8d8cadf5c29bcf1e0fea7aa691ed1bcb306a6680bb63ddfedfe6f35c82bf7ffdf89ebfbfe2666c1b1375af242fb85ffb6279b80af6ddff658fb7fdbf7ccfb76fff7b1fb9c9f73db75be6ef793ab72a65c6c6fbf08f21ffdb3fea6db54deed4fefd6f66ffd2adade3ebcc7da2c4f2695dffc66bf2d47e87df6ffb7bbb7ff9ffaf6758b7af4a4df2cff78860fff377ffea5cbb5d55c5cfdafaedaf5f8b5abfb27bff1364eba6d1fb8633aaf7dc6e5f3e35f439e53c6fbee35c78e0ddcd8b4057b3e7cc736f3ceeea51fdc4c37ffcb9e67a77b4459bf5fbdfeb1ea0efe2f305df89ea6bb9d873ef9f31f5f84b3f961ff63bbccbfdffb6aaae7affad777cdd28efb7cf24f3ffdb5fecaab99b6ab57dfafa2ceef2dd9a514c85c9db50bfecf518d5d9ad6e263fd7117b2bcb17f6a6f271fd8cbf4cfd873d6b9bbffe99f7fe364ccbf3c31af7cbb7f6adbfefddd477e70abf7fcdfffcf8fd165b8fa5d5b546b5ff027e5d7993eb6ef5267f3ffede76e5bef6fcfe89b721ca64afdb71ecb9ef467fffc7ddea6c046bd4ce4554dca03ef1a8ea4cb3757f163bdddc9db76dce135ffd3cbfd9b9fc3da3c1cd5fbbbabb867b8fdbff8f5797e6eb56cb74dcff192e3259d16fcf4c7db2ad6cdcf97e77e133dd1315fddb75cfffd4d2e7bd3fdbf : Nat)

theorem tree_5_09_zero : tree_5_09.getBit 0 = true := by decide +kernel
theorem tree_5_09_cov : allCoverOdd tree_5_09 5 11057 5527 0 = true := by decide +kernel

def tree_5_10 : Residues := (0x5267efdc4752df7ff2ff209f3b5fcbba7f48078489f7b8f5aeadfb5471aca7bdfebffe4fbbcfe5c7709db0f7e62f37e4f7777a6fae5f7ff9aeffdd9ab726969e586e30b3f7fdf4d72ffff3dcfa3de1b32febfd2f794fef3151bddee87affcfffbc6bd6ee0fdaa1dbba75713df5a9d986d9f7bd7feb77bd52fd7cf29a7d6f0de5fd61ceb392aeb7a62dfbedb0172e5f7b5ef2ef6f7b9c13b83b7b576c5f745f2a17ec37fbd7e9cdbf97d4fb41bee6cff3f3afe5f2fbaf7c7b5fe0ac3ddfd0781fbbdfd7d5e7ebaf9ff55f5c6bf3de1f066ecfffe64fca0eb36bae562e6ec9b6e53f7feadc7f68567c5356afdc37eabdabffef6eb815dd507defbfca5d43f45bce75f7edbf5f5fae6e3f676f6ef8efda7aecfc6c73659c1315fbff52fab259fc63ff3861fb61fca961de136082b31b9f29a5ecbfffc73efdcdea9edae96d677fe5fbb9bdf9680efebc10c676f3e97ff6fef8abf494eb6f7c4a3facf4bebaa6fd7917f9d47bf57a121cf22fbbc0f69affeef3327e6aa4e9dad26a5d79de1e6356e0fdbbecfef9fed6087feaeceed7ae2020fd90d52d63177583cfcaa669ffcf7fdef87fa9b45bb6bef2fc3f559c37c47e2ff7fdfbb61757fa9be6d16bfd7da32dd36e92f679f13e2fb5ff76e17db2fe5d575dceea9fcd6e63f6e523b0a9fb8b6be735f1f46732f7c8eeebe7f437bbfbab8aa86d5da78bed0e9bfffdc7cd3b663366ffd5fecd3a0f6ad9fff6b7bdfa9eb9bb172e75f4bdfb171d39edbbf391c4b6fe3bf8c52bf0f7d6777c7effbecbdfdbbfffffee94bd976d33ddd2c1befbefff7cfd79b31f38f1ed94b4fc19fb0bdfee1cfff194efee57a3fffebfafb4ef631de5ccff3136406451571f6c21ec1dbc36b76457f36d93f93bfd346f33fd6bffe5a7cb6fffce2a7ee7fdcbc8f8d0f9baf0e326ede3a3d939bda63d6eaeda8defed5e13d7c6edcee1236b3dbe6c5ac657893eadfb57c91ea635a367dbcd6c48773b763ebc87ab7f7b15b7576bc65bd9c9bc5c7b764c70f5d9f0b1f13d3bfe77e5473fff6d3e5a7ffd6bfccf62cbfdc9fc9b6cfea26ed6c3db8378436f8ea8a26026c8cff33a7b8c6f72df5fd7fffc5ea77f7298fff3877fbd0df983f2d29b78f1cf8cd9ebf3efff7df7d834bbbccb6e9bd2977fffffddbfbd37dff7e3eee6bef0fd4a31fdc7f6d2389cfddb79cb8e8dfbd2fae74e8dd9d795fbded6fff9b56f05cb37fabff66cc66dcb3e3bfffd970b7d1e5bab61551d5dfddec2fe7d77713ef4ce62f8face7d6d1df950dc4a76fc676b3f95773baeaba7f4dbe876effadf47c8f9e6f4976cbb4c5bebfd68b67d95feae86ddfbfeff47e23ec39aafc3f4f7d6dda2d95fe1f7bfef3ff966553f3c1aee8c6b4ab09bf040475eb773757fe106b7f9f7f37ddbf076ac6787b9eba564b5b9725567e4ccf77ff596f03ddf44f38485eafde2b9fe89ebf655d7d2f35fc523ef6d7292fd51f7f6ffe97cf6e63083d7f70169fbd9ddfa7fee6b6975b7957b3bf7ce3fffd37a594f9d8cd4106c87b86953f86df861cffc63f9a4d5f4affdfa8c839a6ce363f375e5bf71f76f6e6fc7675fafafdb7efae73da2fc2ba53fdf7be0abba81d76f7ffd5bd57ec3bf56aca3e6a16fe3b57fefca76d9376746a75d6cd7053f267fff37660f87bcfd63afaaff9f5d7e7abebfbddf81e0bfbbc3507fade3ef5df4fa7f5cfcff3677d82df2be9fdb397ebdfec37e854fa2efa36eadedc1dc839def6f74f7adefa74e80db7dfb465ed7549cd7386bfa7b0f6be594f3ebf4abdeed7febdef9b619b95afbc8eae5ddb855bf0776bd63dfff3ff5e177bbd8a8cf7f29ef4bfd7f4cd87bc5f3bcffff4eb2fbfefcd0c761a796964ed59bbff759ffefa75f65eeeef27ecf467ef0db90ee3a7f3ddf27ffd7fbde5358e2adfb575af1def9121e012fe5dd3fadcf904ff4ffefb4ae23bf7e64b : Nat)

theorem tree_5_10_zero : tree_5_10.getBit 0 = true := by decide +kernel
theorem tree_5_10_cov : allCoverOdd tree_5_10 5 11027 5512 0 = true := by decide +kernel

def tree_5_11 : Residues := (0x1dbd7b9aadddabebad27e9f97fdd7a77f6b56af7ffe5ecd3d54cdefecf6bfb756612f53f553f7973af0196f4c788e5bba2e3ee8b1ff6e6f163d67fbcf0f690bd62fff4cf936f3f19f6be77ea25fa5ed5e5d8ff0fa6174b335ceaeff6a96d5fff7dafbf7c6f77f196398fa87f36cb7ff3ecb86f771e3fff456fe47becad5f2e350b4457bfdeebe55d6e8b7f34e6bc7ba2ef64fa6fb51aaa3d6fff5d10bcf75dbfc06fb7fbce55b44efc7757d9e9fe4c67f6dd26afbb53b65d2627af5ea46c873fdff13e7c1775d74933df1feffffd8a535aa38ff38b7e52bbfdf7ad8f2c06ed9adb5b2c3f5c413fff6afd97affee0b1494589d627cfba56d96ff9e99aaef1bc9ac9fb47dd0a9776bcf5ce9ec0656cff49fd965f6edffc713f6e766dbbabcc75f57eba6fff759fbf9482dde79fc5bd7ba7de23fad9e5165f8f2dd5bf79dfffefd9be71f43adbfc773de2b52d4d930253eaa7dee9fe1fadded486fbef3fea5fc3dbf5cff86df6d254b340edc4f67096cdff5f5831f641cd6d93f37335306ecc530fa65ad3fbec72e393e91ea5ad9f9cfffaa6f0ffd673a3b0beea8991a7fe1bcdd98beff16da2b9f3ebb9ff8ed7a6fafb617ffdd9a7dda3fe77e7ef7cdf7c3af2236363b76277c0fdda3cd3f7df43aff2adeae4fbde2edc5ff2fdb288bbdd1a879affcd4c53fff7dafffbffe7ab537898c8c5b7e7d9cfb656ef2cf5a7d7b78ca7327a77fc67ff2ba27c71744fd7c15a7ddbe4bc4cfdfbcfe27f77fb6eabceefe0e963f4b7fff9e97c29345c8f317feb3bbb79f0fbf7af3f7ebf6bbd7cda6314cfcd97eb774e55ef83d0be8749f6507a852d5a4fd5f3fb697bffbb27f7ee8d33f6be5dfe5dffbeb657bad9f52b7e27b668273b9f439e8d131f6f17d1ec3848c5e56f7667fffeeef9f95bb7da3d7ddf98be25d7b7e7f94ff3f70fbd2d487bfa5f86c2e362bfb777736f3e7b8e94d87cbcad71f1bdfbed2df7ef63e3ad4f4f86ca5c779f3db3bbbb7f51b1d0d87e97f784ad2f7c3bf3fca7f9fb7ae91f467eefaf16fb76a7e7dddffff99bbda9e8c4870de2fa3dbe322c5e70be7739059b791fb52be6d77a9b5f7fee9fee9f5bf32c5dfbf9377ff7a5b7f3eafc96ad2857829be4b85f42f07dea9cbbb5fa6cfcca3196cfaf75bf5fbf3d7bf7c3e7b77735ffa33c4e8b250fa5e7fffb4bf1a5c1fddcf55db7fbbf91fcf7efcc8f49f6ef96a0fafc8ba38f91753ff98ffb9793394c7b7af96bcd3dda9b7ce6f9fb68c4c647b2b579fff7ffd6fbfff28cacffd678562ef744536fd3fe8edd1ef7c9d5ed53fd70befbf2cf16efc0fb91bb71b1b113d70fbecfbdf9fb9ff16ef966efffa1b7d7d97adc7fe775f3e7516da3fdf466ecf61ff9626455df4371739affc3d957ffce7e6d695e25f271d38df7f2d6997c328cdd832b33b3f26dace09be306bebfecda439bc8edc0b34a92dbed87fcebf6f0fe95ff3df7d84adeed7e1fe5def955f290326cad2b51ef3b8ff6d70be39f66fdfffee7bf6aed3c7e9a29e6d7f11ef977af68fe79eed04a7f7e6bbffd975fabeb8cf5776d9b9dbf238ffeddbe9a6fe4bfcda980de5cebcf5bba542ef8b7e4d64f63dd5665e7fda6da977cf91ae468a4a341dffd7a6fd5bfff208ebf0d36b6d66dd80d3c6d7beff7529fb473fc7156b2946ffffdfe3ef324baebba0f9f23feff384d895ebd79192e9b72b77d592edbf98c9fe5e6fabb8fdc8b6a9cf7fb7d80ff6ebbcf422ebffdaf15562b7d97c9bdd1778f59cb3fb45daea9f5deff7a88b42b1d3ead4df789fda8bfff1e3bbd874df3ffb4db3f857c671a63fbbd8fbf7d6fbffeada55bfdd5ceb334ba197c3fc6e9eade97e915fb9f5be63f3db27ccbffd1af425bc3cf7f9af1a3d9dbfe345df1d17769c478cbda603d73a7bf2abf2bd219abb7f5bcdfdeccaaf2cde9fffbd5ab5bfb97aeffa7e5f92d75f56eed5677af6f : Nat)

theorem tree_5_11_zero : tree_5_11.getBit 0 = true := by decide +kernel
theorem tree_5_11_cov : allCoverOdd tree_5_11 5 11069 5533 0 = true := by decide +kernel

def tree_5_12 : Residues := (0x5dff94baabbefed1dd3b3efbf13af9ccf3f6fbcb5fdfc7ba71753bbbef737702d7ef3f335491e85f9e48fe5ffbb2aebef30ed2bf5478d26f1154abfbf7d66651f3f5fcd96b382e5be4dbeed6b0e45cd293bfd96f64feff61ff7393ea3b7598ff7ab6e7f1797697d438535f1b767ffa17395daa9ff1f976b6e5cf7b87e33bdd8cbbfdbabff3a02deddfd5eda5cbcfb0bcfb167e2f7ff37f6ba7ca92dbbc95d01f4b16f7e8ef8a14067ae66751faaede9d01bffe0f9749ee9d939bbcb7aff637631ab78b848da5e3fcf9cf73fe707cfee7fb75f4b9ce9e4bde7f74e69c5dfdf456fffe9ff9f63ad9ceef7cfcf7bff49df7d9bbb2e2ffd379601cef2d1ecfc47e2a3cef75da787fecd9ef257b4cef5fcaf2f3fbe88f1a2ed8ef7d6751311e4cfff902b5fd45eb9274ec1cfd5ded9e9f2f324e2e35fed5f96cffbf73dbe8f25bfaefd37fe9f7ec556a74ed8e4b326eeb7b75721b66be175e369e9fdf9b4bc5eaef7e73dd00ac64f76defe2fb1ffd13dedef1c775d64dd3d9fe57dfd3fbe95fe565bfbd9eff69c8ff8ef38261da66db62bffbefd4efb7367191fe6bd67eedb7efda94fbffece66e79f7ceffbd2efcba575757f6b72ef7e8fb7bc98ab7e9f17f38ef454e7bf74dddacf385f3bc7fefbdfee24b36ee3933dfff7e13da2aa918b9f4cba3e80dbfbebfcda93bf2db23df864e74efad611de7d871e2acf1f9ffff972b73787031febaa584f3c20b9beedcdfdfebffea7b85daed3b7970fedff93da77fbbb1dbdcc2628fefe2fbf3f7d13dfafbcfde253d744655e78ff7eaae05f38f7e75c7eb2f4198bdab777f9988d80f55f3ebdfccbff0c6ccbb6bae65e65ad1954b6beff2fd7f79bdbbd182ff53a66ebb5d99933dcdaa7cdae27551695ffdfd795db5fb9f96aa77653dab7877d80b59d3c5bcdfd994d6ee99bd95d5effabdec4fe11415f857b8e5fb2fd00ff3fd3966f81c5cdf7ab4bdac306d8a5f466af5662fa51b60c35bd2d5efb3a381f669cbfcff00bf4dfa71dea1fa82887f237bd5ff7aba9bd99776b299bfb3da3cb9ad01bee1ed5bca6ee5569f9dfadba9ebfbffa968aae475b3e55b3bcc999badd7665caff418bddbd9efebf4ff7d6d2a98b5a67a675d6dd33630ffd33fbd7cfaaf01b1199feeed5bd1982f4d7e3ae7ef1cfa07557eff1e7aa622ebca47bf3df5fbc8befcfdf47f7f146433bdb8dddfee5bc9ffb7f0e9edcb75ba1de57ffd7fbfb3b77d9d043cf21a55d7f8c0e1eced4e9ffff9f8f35478e1be7b886b5f72e7261fbc4db4fdc95b3fd7dfdb017c5d32f9d1895545bc87efffbcc9c776cd2477fbdf7fe3dcfa1cf35bbb2efde72a2f71cfe8f97ed5193dedf17ef74ed6feaeaea5d3f74bdff73ef9e766737ffdf295bf7edb77e6bd67f898e6cedf72bf7dffd46db665b8641cf71ff1396ff79bdfda6a7fa97dfcbfbea7f9bcbb26baee38f7b7bc8bff8df47f7b6ef263500bbce7ef757a3d2d9fbf9796c7ae87d66d84eaeded7764cd271b72e56aa37ef97fecbf75fda4f17dbcefdff369fab7fac74724cf4f979b7babf38372e49d7a2bfad409fff32788c8ae6bef71b7458f117dfcf4f53faf732dea4f79b37fe1e5baef73c547e23f378b4f738069ecbff474ddd9befb92ffdef3f3ef7739b5c6f9ff97fff6a2fbfba39672efe7bd279739d2faedfe77f3e0e7fcef39f3fc7a5b121d1ed58c6ec6ff5ed3dd9c9b97792e9f07ffd80b97b755f8ae6675e602851f717ef68d2f80ba93ddb4953e5d6fecffef47e68df3d0df3d3a5b7abfbb7b405cffd5dbfdd31bbdcc7e1def3a76d6e9f8ff955ba9ce85ffe6ed8faca1c2be96e9e8fe76d5eff19aedc57c9ceff86ff7f26f69bfdc94b3a270d6b77db27da741cd69b3fafcf8a666befdfd52a88f64b1e2afd4b70cf7d754ddffa7f1279fa17892accfcf7eb40eecef7dddcae8e5de3fbfad3df6fcf339f5c8fdf7cdcbb8b7f7dd55d29ffbb : Nat)

theorem tree_5_12_zero : tree_5_12.getBit 0 = true := by decide +kernel
theorem tree_5_12_cov : allCoverOdd tree_5_12 5 11171 5584 0 = true := by decide +kernel

def tree_5_13 : Residues := (0x1ac8c13daf7dff66dcbf7e7dcdbf9bf466da1b7f397ee069586a3fb519edf77ebafecbdece65eef3f519cd3b727df3fbeb6eeb5cb38ce7b000f768f4fab1bcd45a9530deff3f5e73ebebe1fff7ed3df8fddfcc3bee58c5b85db3a6fff8bdbbf9a5bfef8771fefede4d57e4f2e3337e7ffd56ed37dccca799f8e3deffcf3bf1af33dfb9dd6facb42ffe3b68ebaf89afd76926012fb5a5caf07c3fefa6df971635eb17def7ed6a1fdcabbb1af78b6cde74c90ef0957327de867fc957b37f36142c78276eccbdccfb765467abff999d9f3ead6f84e7126c987aecb4eb2af76ab98ddffdb3af76de9b1dffedd7fb7bcbcb7fb010ff612ffe5ff31df2677e977d726f467fbddc1aefe56ea5edf7ab5a1bbce7c526fffbe6cc83f1eeffb3dbd4edf973dfa59fba0faef9bd7dedc9e7fbef661168dbfd7c0c743d69435eb67f6fce9afb0df19dd5dfd7e7aa6e1867b3ff719dbd0c27afb5c5e4ef5fbef11b39362d874fbf7deab0f7ffdb47ef167fc7f3e773cfb2d8d6c4fb3be0d3f1bf7ffad534a7e3f8457b27f3bf2fc6f7fc36ffd7135e47cfb53f94bdfadfbc747da3bfdb9cc8b7f2fc7be5f4f35c42f0e9c776433df6bdce9cbe9e5e4fd6f4b5a10f766cfebd1e7265ce99be92bec7f58c3f7fef96e9867d5383e9b14c7d7959f5ffbff21efd73684fd719958459fdeaeafdbff7efbf7f7e3decbefc0ff92be57db0f16b4b4eac577a5dadb3be707d89e1535fd3fecd30c796bbe479a7bdee6af86ce8c9d7db75d35b977bdf7dcfc2be5fd7d7beedba5fd3da51cfde1afe1531ffb4939fb58ffd6fed0bc9457deef4d066df9d74db5ed8efafe6c377c3dd46b6b3983febb693acb7cf3dfff8e6e1f729685df13603d58efefc9bf888effbadcbb77385bf6d8b3b84733ef5928c776d422f5cfeffefb265e9d7d2fbfe3e8675fdefcf3fd38facd3b23b173e6e4b3daa3ba929bff5d844b2d9eaed6697b7b17b7b86c5e2df623bbfc6b68ffa7d619afa76b4afefff76ee1456df5b19b7ddbf323e49249f133f6efb6636beda8a1ddbbffdfd4b5b97d661af97fc5b58ff7711bed1e8d877b7a37b7a59add5e6d34886ebff652577156f349d9f3a371372cd7c72ff3cfdefeb985f1ff7d2fae5e9937dffdfcebd10adbb8c526bdf338877346dbf6873bb74ed77fdc447f64fdfdc6af01b23ee85a53be1d9c7ffef3cfb4d725b75ff06735b58aef0fbb0d9fd7dc6deb6cbae7ed982cbddefa8a4f42dfdaffc6b7e724b7fe32a1fd61efce296f2fe976ddf7afafe9f50fcefbef7ba76b2ebb6fae4c5cd87d59def796789f75a78c32cdff2feb2a1e46f839f736d6e97ba8d5cb4b5a3c36fa9f527fc0fdf4def1fbfbf7dfbff6fd5d5efe6886a663afc85b3afde13ff7febe6a7af8ca365f072af9865da7dffbf0c6bf8df525f665ce9939e2f5fcd9bbc216b4bdafc9e9e5f4e5cef5bef309bb8e5c3d08eb3cbe9f78fd3fb44ce76ff716f8b8f7ed7ef4a7f2b7cf89eb23affdb0ffbd8fd3f73f937a887f1f94b2ad7ffbf63f2c1f737c8dac6d37cf3b9f3f8ff9a3df8b6fffbc355efbf7cb86d1b273623df7ebdc9e8eb7d790c2f6e63bff379861d9579fafeeaee63ec37d65cfdbf9b5eb0a5af0b8c0faff6c5a219bdf7f9e4edefaf67dd7c177e697ef3a7edcaf6f37fdde3f04cd9f7ffd928f9cf7616b57bede95da9fdd60eef7f98bd93afba5fb993ee33fe9ffd21bfc2037fb4f4f7b7faedffee365edbbd736ffeec6755bbd535cb4dd7864d9239c87dad5f3e6e667ff5798a9bb7ccef4cddb9078d0a1b3fb37aa4ff985ef933aa43dc24cb9ecdb47bd637754efe15adfbdefa35eb1a3a7ed97dff0f83d4e96b7d201925bafd647d75c5b71ffd0b4d7daee77ef33d63f73cffdef1c7e6794ccefb2ddaafff9fb331d3c9faac9edfdfe3b87dff6967f76f47ffd9736e8768c69df70cfeefc7ef2dfbffe1f5f5f39ebf3fdec32a568acf6357cbc5bbc00379cc734eb5ddb5f7f3ef93b72ce62bf3dde99cdef4dfd75fbbede62b7f1586a581dfa73fb616d98bf67f6cef9fbf4ed9bfefbd6f20c4d7 : Nat)

theorem tree_5_13_zero : tree_5_13.getBit 0 = true := by decide +kernel
theorem tree_5_13_cov : allCoverOdd tree_5_13 5 11677 5837 0 = true := by decide +kernel

def tree_5_14 : Residues := (0x17e6f7bfe6f3c9eb9bbb6a32fab125bdb96f42e4733d37d1cfdde89ba8eebb17fb3c6376faf8286f997f6e7d5b424e7aaf3eb62dc88cff579f4fd59dbb3b292fb78668fbbe77b776fa59c5f7cbf78481a9944df4eefaffbf2e6ffeccd1e1becbc3aed7c0bb7c1d33cb5de725573e6f2feb711e8fda6fffa723a63fdaf90b9bbbbbd695e2d9d372f1ffdf7ec4d3f97a7155fedd3fc0bdee7179f3217bbbab75bdb29fee3d3ccd49fdb58b2bdff6efbb1fb679acfadaf5e6abdfbbfbef4bf75bfc9cdda7f7f2eacabbcbfe7d9f83b66bc3d5933cebb4ca218cabab784350fd1dc6ee356efb3f3bf92898a7e817c73b7624fe29a7efbf0bb3cb8c7773cdef5defe6e39ef8dbdc6cda3af76fa67fe4f7faf7dbb5bbedf25bfefc5975a891bbbeb9ffb8f0bf775c7befc63ed444f2ded6e2b317df55806c72f67ed78e7cb5c36eb73aa47f1a0f9cfc49fa5b79f78d51a516f3d5d7f7b5abfe733edff6e75dbbbfc6ad7d3b4fb8fbeb9fe28d775cd2a4bfe393ab4d7f9ffaeaeebb367ed9afdaffff7a6c71bb6bef600941dbda8bf96a99ed6f7bf4cef6547c2687d9fc1ede9ff97ddbb175bfc4658bb6b1768df7cdc1109fd9ebfdf7d3e092d2c46ffbfcf9a7bef87f377d7a3af927a96b66ed4a9bfff5fcf9ed88cd5c2b315529aee7ee7d9e5ade5bbcdefaeb7dcdf34ef0671c763da88278bb3fca9ea2ed6d3ab67f6522b1dbb2b4fffecbefffa79a92e7ebb75e83b79ce57075376bf6b4feff60ecf4a71db9adc9e5ffd7bf6dfd57aefd3cffd907dc1bd4dde3f550e7bd6ff8dbfd7d61bb79f13ed115cd7bef7d75ddd75bb72be31763e6dbd51dfdb918ceb5dfd7f127fdf9f9eef4e637e14a440ef6c553cf01df8d9bee9115f8dffd7ff74eedf9f736741e6aee73e35db37ee930bcfdbb395759bbd8b38671cbfc7e7dfe27f1513bf7ebb987fbfa5bf5fa9dfb9ed852dee5f4f68bee3ed7f7f6b9fab33ecf3dbbffff8c2fbffcff5fcb1f4befc2f128fa0a7f0fd9f164bad99371a4bfad13963f79e7beff5f65f6263e2cd15cfdeb5efcea2cd1f191be9bebfdf79e7bf1a722d7f4963b266d749a3e6fc3f9417c523d0fdf4be34febfcfff7d0c7ffff76f3cdf3357e75bfbfadf1df45bcbe9ded286de77ee57ebf697f7f86775fbf722a3f91fef9f8ff4e3987346f766baa7376fcf4325dfb36eb1f39dd59e0b9b3be7eddcbbffaffec7ea225df66c7ee03cf2a8dbdc0894a1fb19cbdde7e7eff923fafeeb5cc6276fee2af6d9f1ba31f53b76baeeebafbdf7acea22df23e7b761afaff6c7fdaf79c2abf1eecaf60ef826ffcf2fdd7aafedbf7affe9e4ed676e394bcdc1bfdfcb5bf5bb2b83a9ce7b705ebb75f9d256797ffdf4dfffcb5376e35129bf9b572dadd15e54ff374790456f1b8e3983dcb3ecefb5d7decf769ed69e6f9df9dd652aa3350eacc46de7cfebfff654add9b5a57927d717afbb3f87df7967cff7fd88d2d241f2fbeff5e6fe4220ecfbec5ba35b746988ff6ba376efa7fe5ede0fe6f8590f8a9bdccbf7bdade655a7f456f6e0a401bdf5b7638d97bfffd6fd66df9b375dd5d7fe7facb57271ff4952cebbac51fe75f7c77cb72fad58ff776eb9dbfedf339ff56b7bfaeaf3da2962ac7be7b697e48fce7c163f89573b5db0eb4f9c7adf9bd38d806abefa3351daded3c88adf18fdf78ebbbf43c77fe75f7762456ba68fdff693edf76b76fbd7fbc9ff997dbbd716cd8ef6c7de71d9fdeebdecf3bb8c74f3743f7df9651fc91bb738fa05f9464527f73f37ddab1dd8ee2fc2b087b5754c6114cb75cf326af0f59b707e6f9ff4f754d5d3fbf96ece4ff6bbf4bdf7f77ef559ebd6d7cd679b7e377ddbfef5346b6fe4accf2f1dfe536f6bb57777a133e7a39def40ff2edfeaa397a7f2c8dfbeffe3d3b2e6d1ea5af777767427d6ff1971397ffd96fc5e23b5fd3d9f3aa939eeb4f32e0fb740fadd70f4df61e2ccdffd9d3f7fd7ddcbec8a6560487bf4fbe8e697dbbb7b9f77c5987b7d2537376e6afcbe7abfcc44ed1b5f3d579c90b6af9dbfa67d8507d7dbb18f37fa375dc57645eefce2fb2f3389d0bda76f692357d315b77675e4f3d9ff7bd9fb : Nat)

theorem tree_5_14_zero : tree_5_14.getBit 0 = true := by decide +kernel
theorem tree_5_14_cov : allCoverOdd tree_5_14 5 11897 5947 0 = true := by decide +kernel

def tree_5_15 : Residues := (0x1e88f7d63a7bb0ffa3f67a6de495c9ef5ceff50e7cd83e97ef41dbdd8f6b56fffabeaccddbf6a53e65338889dff5b2f1c792954ff4fe3edff751bfff7eef6ceea12bf1767dcde332f3893bbedcd75d3affdde4fec9d5f6943793ec8fff4cffdecaf53f06cefe65f633ce7dcf85e3ef92be6fe4fa113aff81b6bbfffdab79fc9f3f6f5adddd719d1bdf8b0f2ac6dbd3f5ff5f7d5ecebaf635b3a7c57238b9f70ecba5733dbd1e2befddfdd6eefeeebd796b2d4bef7adbf8d23ff1ae4a98eaedffeae4f5b2465d535d7b26f9efb9b47d7fddfa5fe4a2c4f9b5632f3115f3dd8fd5a6bdffd293bf6c68bcf917d5987bfb77eb9eddf1e3bff325197f6c8afef78acf6af7a85fe8fd1f6bbeaabc7de65f7ef2fc6e577786f253b3fdecd4bf1247bcae54b26aafc6f1ec422d35d53dbc79eba9357749ca647b5fe633f7716ff86be1e54f3d66771697877cbbfdfbdf5a7ff97f3b78cd602e787bfe37bce97f33ddae31f5f1b49d1ffe7f17393b5fff766d6def13bab6ff36f70ab9053eb1f9e97bb67e93ef1ceb7cda29c92fce2fcacd8745ee77cbdbe73ba0adde6ee46fe52fec78d7b912c80e1db9fd90e7fabf5bcbddfc13945feddf0eefeb8bbbf7325c9a7fedfe71fa1d5f755d688c7cf5f7bd5b7f7f3d14aff4fecef244eb20737fa37db5effaff564693d51a77f36ea9e7aee2df4bb2f2e596f744b69f09ef5fdb615ead9b0fa787f5f940fa1f63fb8c4cd4ddcc4aec5fb3cef7b85b2beaeb8cd59be87944cdcfff78d3b439e7aed1fb23b7ddb77dfd9eef5d5dade83f9f10fc52fc5f7bc6bda90eed7b193f871bb0dd77cf2ff9922cdada6887ef3f9fff72a884b1c3e595ef73bdaddf3effdcedeae69eeeaa56e3eeebdde2e1e6afeef83ed664736abdd0978a1f13f6877fefd6ef0f37a9d366b3acf32bf8efe7ddffe75a3c5bbbf9bee717e5b1bfee79b757d6af8fafaee95f3dcff93cee13395737cbe39dafd6e71f4fb3aa7321dcf27fcef3ea5dd7d7c7d5afabb679dff6369fa39df67f7768f16b9ffeef9fdc7f533cd7359b2e57b3c3ddafdffb85bf23e147a42ef55b3899adf07ddfd59e1d1eef5ddf1da955dde59d5edceffdf3eed6f73bdea69f0e3484553bffe7f3df84596d6cd1267fd3cfbaec376387f2637addc256f58f7be8fd28fc23e7f05ed6eaebdde6fefbb6efb7137e2dd79e70b72c7bffcecc8a785f66acc75d5f536877bdcf37e8dd48ceecacc8c77f1be17c0a7ebf8797c366d5ea1b6febde43e5b48bbda69d3d374bed1dd79e55db3fb962af2589abfd7fdeb6fb17fb38135c893dcdfcbfd4a2f3fbfb6af7bebcf8c45aeabbeae17e39fedff964e933bf77475fddc3eedfe8a720feef4f6bf57f9c26fe76e1c04d2277ac78dfd29fd89dd9eed417739f6f4fb9de8b86cd4fd1cfd24e516cfb5ce3df25f9b77a5e7e35f2827543bdb3fdb57723dedad9bbffeb7273a3f9ffe2e4b63ebe31d6ef33fa5cf7b1ff7879d01acc7b73fa7ff96bef7eff74fb87a5a3b99af3ca9e1f587fda3bbf319feb78994e4bbab2575e78f6f2aeb2d108de3d8fd55934a9d4f78923f4acdeff37293d87bba9d8fd3dfbe99ef8f555f75be2fc5fe857bd5bcd47bdfd44dbfa62933ff71e3eede75fbb7f7866afa27cf458dbf7252ffef596afc6ef3ea233d31ab67c8d149fe97eeffaf8b677de7d937aeb2ae98936bc9d5ffedd5c6549d63ff12c7f6d7bdf4ad35a7af5ddfdddaefeefdf51e2f6f33a974dc3be74713a8f9736b1bd75cdeafbebfebf2f6d8d53c347ef62e63aeeed6bdbf3e4fe7b56ffff75b607fd72217c9fd9f527df1e87cef9cf31be99fdcd83f2bd4deffccbffc4df27b0a5beae4dfc9eeffd72ebacedf772473d331ecef9ba3f5215dcdbddfbfff62bbfedf1fcbfcaa5278e3d36bfee44473299f295bf6eccd5f57ffdab5bc6ef6e0bdfa5f06cf9c2bfdcebde4ea49ed979bf17fc377971afbc45f : Nat)

theorem tree_5_15_zero : tree_5_15.getBit 0 = true := by decide +kernel
theorem tree_5_15_cov : allCoverOdd tree_5_15 5 11177 5587 0 = true := by decide +kernel

def checks_5 : List (ℕ × Residues) :=
  [(11093, tree_5_00), (11113, tree_5_01), (11047, tree_5_02), (11117, tree_5_03), (11003, tree_5_04), (11087, tree_5_05), (11083, tree_5_06), (11059, tree_5_07), (11071, tree_5_08), (11057, tree_5_09), (11027, tree_5_10), (11069, tree_5_11), (11171, tree_5_12), (11677, tree_5_13), (11897, tree_5_14), (11177, tree_5_15)]

theorem pass_5_ok : filterTreePassMulti 58666017264488536642144195040682393388006621008633404871558640741 checks_5 10999 2 1 [] = [5, 6] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

def tree_8_00 : Residues := (0x3062b59090d2a283b041d59605b0a12d3640011880c08473c850e5d02e2a3a34040a0802b4050778c01e0980161dfc3c19c0127809c020108e055224b01dba4d04045b13624b1ced13396a7081279551103018bdb5e272f1041104622601552238c2b564c064e404118b0304f8bd37a6231405c1ca24048cc7149115dc0f295ad172af0d6860816c3927860310043c160dac60344019099e502700aa5308828231dd5188841cd085e8e064f47da10ec52080286b996504029e4e0d399530d42899349008610c280022439200a20c50d441242e025b13527d04c7300677c44bcc910580298776d8c188eb454799314c96441e62650886b2014e330288d0220b24dc43f500158ad554219224562059592d8529cdb0c898d092a9720460d2661a9985b0058aa3584c1402b54737b11b88e44130a1b8d642bf410048918c3c35383aaf025d012210c411352c110a4800a8190885296563c081bb8000792e52e104051604705a0ee23c213810858e3a5ad0890400031338d0808df810e896b6c6554a42b5ca19b96a92c35d513802d559a4d8421058414338840c41e28cda9700092b98f104f0cac00c4016b0e26e71c9fb57964d56626c9e890ca889071006c3871b69aa1d60750a182610d0a6e1ba819d8f576ae7090cf820b132cd1aaf5a02680d46b4ff2a8291e1e495472a1b5c922534835190c0683c24a9d28c879028e56a949105a2a05107040526255021150be060d0348343dec292d7641cf113cad06fc8a301985c345444520f280bc3a648070b5b954d30fc9c8d41f31a1592888e2c3013215154005c191c45ca19b23c875350e1173484372854020093718689a2102c12108148802d1311340a2062b1cb32ae49202682208818a244f2012e3cde001a29a8148615504a85696430bdca350403b00ccc5873ed26229f560027bb14c1c3070d913148004d64ccc1e11901906321a9e10d87485fc826e6fd8310c1b6084a6c7207b9483243b0511080a6eee8a8baf105a2930ac30bb015209a2920a166e3686e23948c18029b44d20166186b60e6bbf4808b6e9244b2e43920442d027aac5e06221084909a646231ae7118801581280244a5ddad7619c906129101c045d0c88b90e1f8b0310b394d9ffcb458440425835e2874a6b4fcc165116c483200926c7e00413912851e610dc725918cae15a0080101c586b43158122104f52c8907caa6ebe04613232280ca04d128602746a91f846203a618d91938c103460503a21934d062c683ce077be21686a02cd3d211f2008e0ce11d47c90c168cc68860501d3456dc601c2cf295a06289fd42158e00d41aacb00ee4f2466083520c2219c5ba0e42d2695c5c812a3e6aa1a9384239210533d134dd8e1ab460ce88a01254256247099f5485843dce9032a1018022284b62e30f604e040a4b0e1c49d1d0123b8d085001612fa085d380064c48714f814a3929034006408959d84cb4fa1be836ae1e069cc2280582cd492320e632ba69a0005016544c2089c90b7de24382910a72380ff948503a0062667a02c41c6d1ba287d1484606e5416f4e0bacf0007d9b3202a3b067644aad06d5d38c218546804155c460248a22934ab4bb00d51f0da4ce94a8c8e0612c259a5746d070c808221411c21a180429214542e2160184140a8ec18702818217dd218b128a46005e2101826530157b024a9077ac3a10c48802e834c39c7c6b9ad6465b27d994f83098460281d53cb75b38f41001a809300e2e0e13a2be868e6162628c146d451134050423628578522000d4a37278b62e298b08f522db90431a646ef0a618744e74052287e5221091483a648e0570e4e3314348638782c41ea0046432228471531e469310ab0e6382a80c459133c410c44984504da9650807022310e89d0a39a9ab5414d3060325370eb5ba8505914470ad : Nat)

theorem tree_8_00_zero : tree_8_00.getBit 0 = true := by decide +kernel
theorem tree_8_00_cov : allCoverEven tree_8_00 8 11003 5498 0 = true := by decide +kernel

def tree_8_01 : Residues := (0x1838f000797488e514c84220a0a415c0d0ce4a8cfc845018b01f81c3249ea7418d6491132c612ca628ce9be82143a8873d012be50ea1fe187160741d0d926886102303b166804628c064567400154224e2afc501a82c616ace80864a53b40d801750341e7c9d36c686001b920b919b00600a1e3935255cc892a6820956db435a8b050dc80108002208eea71052d0a401b6170a29212001094300104489413d7324101896a590423c1dfd1b9220039362a216c490fc4553a1979683c47520b985a0841929729ee00360e4559544e0e64b92c80b2a962da0388ce63943eec4e0f39d2d699a39a8f0d800b4510ac8849be1e9e2dc250a101f0df0369e2d40008e5170c1b86084f430645c16c288291f34ea01218a91c69cc751847a48a046e07ac6fb4a9aad4609220c874222a62400dc9015afc27b98c8800028243920400a0926accc848338a04001484aa90e048391c53240d0468d1681c04bafa214818ba19989ecd04d9035f26511c1cd91e5d00c644d5fb1424420b55f9c0d4b5e0106160238801c40c28ec40660200ea3d05f36d0680874896e72a1caf107941d24056a5ac71bed03493f20a0aa060848a0362f2617e490a09200eb6583662788431ac0eab9230953821297428401d062d59a544c5130a923d6e346d0c5c46803c5136205b732f210060862680388020d51bc0134286eeca0b4e18c818401b4f80013e3026c2204ad2306999002891db3e6a8ae1454164a8ad27e408098301553474919bb23fa86504b381f138a90959d103e48e5bb028177dc9450d8005b506a3840c331281244662285988a92304b4d000074248a79c644c2fc5fb3948fb0e198a2a8a681c45c287a4a2008c39f21064e9142ad77356c812482c250a24e72af264218bbe2006c0fc6e67242b42899a44cd4612839a26c2813172c429c03085f727cf04da82a57141118033c54829b574386baa2488254c94d8e8dca884a5600982346274ea6504d908c2082064266db49a81a59474d25364e3469c680e648ca4c3d80b90020a7722093c71bc0e40582354067e4ec9c399c142114442d0a38500e002b311416b08c8d32016995c720ef2844689c9d08b98430aa6848c4105d5c18d004b1c00065549650c4fb90401c60ee95bbe271a1a9d5c5e4d6d16ab05014b28582288c7c32780880122a32db684fa09a336aa4c01a6504645204c501043324431724a3107b88e3f74214c21cb34354063895e1e844824527120ba050028c128809a1e40883074e6ea9500e416436522b4a124a8a8980b4aa1224980af14b5e0ee81882041160045e5eba2445f22a23e7b0821214221d82cb886185824ce7d813001021cb40bc613dcb2f40325508ce200a44df7a0b2542e50a70876994648435c926c40ffbd1142c06bb4e10a8b0e9c1ca5b8c43010a3aae18c6320999d18502dc74203101602591a32ac9063681d897184151957e7e884214a68aa9f119b8b56e04109ccc0606eb000ee4802c2a80055a3ed8a58af8928d3b3630012a8535302b0c388c863b618c96462c609c00d5f2d8422211408ca540986183084ef2008846d8529d2844114772f113e4069c57601c00a253f0ba6532c30545e0094242426a4f96152118dea6c540a6e848a8802ad14102d2825309202a10099dcc4582da751511232302158aaa29489042c30ad6a00c2000412e858138828ca70e8ed3fc385c240a1060485d6747485e6e6cf388124121077727350c2d09d62314e0fa09d00b0221101800a180382478c936abc30212f6e01385a8144051046c101480944305dab1d0e01b4871019e8568c966403cbc546ce8910049258e2189913b88b21340e1805626b24c34e184d5db648af901105937c20dd7b67bd2198090b8b7f2120785993a0c1b402160033c29e24e914e9e409122069192a2fd9cd40726611229e3be30072c6d0f212685000e5f5f7 : Nat)

theorem tree_8_01_zero : tree_8_01.getBit 0 = true := by decide +kernel
theorem tree_8_01_cov : allCoverEven tree_8_01 8 11113 5553 0 = true := by decide +kernel

def tree_8_02 : Residues := (0x16a8b90d00152e8536924811a1b1e724ac06ff95d10088a91d418285828a2909ce5e68568c5940db6d803d2a012209342108632b3201822008256bc028500905380999d65171e07105c3a0b1e004a4283e4717ae3286e28e8918a448c411e90b8a20018328e4e2a82cb423120802750162434ca3e9453fcfc025e6090b559044505064a22400509ca8c2aa4c65118a159a90a350462312a452a616fd924571c4643b8408030206540c0c0789a20860ccca883201373061002117a6297d2540cc93902803c79c4d49030618188a411e0184681024251a4998314848c3a76474bb860a25410182280011691211ec32028a6acac695e4c6344acd8a1f234454540bd10148e6082929000708b04e00c12ea17a6830794ffd12882f8e1401893801d980faa184742908cc35420348ca500401500eb04200a0c80830082007111177d919280905105c14fb4d552cb57b532441400a1c0d30c8b70398a90d7c6c628232d404c42e49cc14e95f00a6be8568c324134cd02264ed9ed20a0820cc384c2c1182513d900200fb10509ea0df1555c812203854184456dd23a8042364604152d3a9a5b5606a39820482548afc843645a032ced87c65cd50036e026f9381c03c3b436a11200e1427ec82b00d65884208bc4069102e844b80f01a1915214aa88a46338e36913194cc9f86ac9444a5a9729d5303869922610ca2616002a08d58599d13203c11b6430f7222942e391478c0905e40f1a0822a3907d69602e1d202ce88c19188f45b040dd8116150edec2483602b5a9a82ec04ea110200320bbc67e4acf234014a2c40e8034028124e15ba41925b1ca6c2820801485ec6613ce988e43443e5208ad30061320a89f1576105845546864600e8d33ded4044819f0ce2631052cd7a6c2b19ccb994f5601592f1b016c0e1c208be53d4315021020928830d1187908053206c37d2e572c262dde11195b9e4481630cb50c5b298e15908ac82058430b4f501181ae80d8b1d59b924d220b2480a45fb524197d5c73326a2525394b4431c58789720910f8243244eddcb9908476860d606a0de30e2846de0a40101e0d1c300715a01a485cc08a6c3b45a035526048643000a2865783a804570879023291393a036c02a94c07f22d3d0310280dc170c4278f80182d582603cc212334c071452ed91d49a2606a268ef820b63e025038991c6028f6b0067d54170a6b5d9b928e940164186ba38b01a3cb2a017a2105574cf09cda5532c7618d6ea32802afd1ab3d386b532a4ddc724975103a14c20400a82520450892d593e1242028787452a4292802c49c03becc7db159047d19550c5d4ad065850c61088c72642e3314216e21b2d4a5cd2043585bbbd228931fb0a2a2d9780b906584023c934a6c85590385b0282212e210274c05f8c75ec60a7b3d2bc1d04b9ee0000026af31209abc70c0853cc3a6a6a1d898611111101463f23400501ad08089a5c301d43998d569509185758a8545162e9526d20181c0e2171f09109532921025dd882ad2de0b108a4f3aace402b2448cbfac60a277309b9b029842e017883e07650c4232230aa6c06d568990e8814f84c5009d6f2069009b4d090848d8a581a2412b503b8d438188e4883d713248c4f010943a52dfe92810812aca21850040034794a8087a8504741a080402c25dc64029220003b3400c13ed006a1d2690344c4b506f68f3cc6e044220d215330403484f3889312049f68c318a09154902c4437c821a12c42bef825350dc8ee90eb068141a90f872f2acf36b5231b5bb5808e80e3ac9bc40249852f81f22394b826c8ce1128b8b4a92a0a238240469a047711e22408044d23088734ca66e15802b02840cc99431280a86653448707213c3b2ee52c299990440c438bac37ef5110438bc66b1fd210bbe16701ab8d90c4e7124b498fdf53c0001410b74e6989c693bc093d3a03b9 : Nat)

theorem tree_8_02_zero : tree_8_02.getBit 0 = true := by decide +kernel
theorem tree_8_02_cov : allCoverEven tree_8_02 8 11117 5555 0 = true := by decide +kernel

def tree_8_03 : Residues := (0x364a01c344048216142f0ba91e9e0864c4362d4cd159f232a084c01ec0e4b0f980c9e10c0000802cf02247c603c4025e912b04a2c6bc80901000215012358122c019018c1972c3f192962e030e6a548b5b882229f1348de1206900501d9af546595ce54015e6bac511d151821ee824471225e266e2922055dc3c08acdf311324003d6370c465a691c5f22b530c588c5865a8040509a716004050844010149ce0280801ba7781a8819212beaa704313ba50f87385970c6554af955d20c0ae351c0939de10ce0283a13622c43c5ef1484044b0a811811881044af9b1dc26a5d76b4f2215a2e3781577b3248915d7892cce20175022801a4e0c26dba4a5804a0730a0d9af390977303100009114fc802ee42c735208071fa248610ed654154bd193aa6c52a0020ae60e0cef8a20014f0268872d310c91c04b190b110145f2e7720480d2b523e268580482a7a2bb2861b081c3c60bd7096c64094a4419f4616408125828341e07af0d636b84244e6a202d2738f38806492c91380c213ce604078589281481e0718941b2d1cd1136087e534f08081b8907d4232571021191012521b125494b08d4cfed1088d40b5e6e8c203190a05b000c2147c107b154c27341863723b3299213a12a5090c8434d504f882e3132c654841ae545294b08264b0174babc23b4a088288580f2f038723400015564f121b5ed5e577166204c1160857d08486a21206445820cec80658b32920c86402d249a8432003657ac381c031a1bc1059d064a23080199e8546815396005313bc66480811985a0274aa9d03474e9c6100a4722a5d28c418320943c25605d08847811843e9706b22c90863f8c8fc5ac900a825e801244210392d27e218b904508888e1ac8d1bb01720221d8939dea7a060f8cca8f84d65b081d0a55de06d81048fa58582101318b87417e672360c2624a08100402451146a4a0d0a90badbdf6f62a089b4080ab0c10ceaf065e386190090a35ac89494943234c385e5cc20911d004584ba21d71020e5735d201da8000361e781551941dc6c00cd1b93668185ae1028b35ef2d80948b28e2fdfcc834406f081e4289b8c408a02ce4f0a015c5541d2c6159b499850638264085802238808416189d5223f31255ca0a19596b27a8e5a44a3624980c642858202dcf4f86081d634007624e22e539061590826080aea1c749033c0356e2c807e31a132b180b4c9464046b0d490f04fb14a12220c883c233114e8a87100f014f86c961aa4088518902623017b883e08f655de0e23282b015b02a0090b43ee27149149e61828d650c1b05841b92802202b040aa7d1b834e24717ccc56fc4044554b12aa04df5fcd22c20b40ad0102142899140cda8416b7864416d862aa6898d78642e998100d4828f5a0c314461780a30010c09537acb12319dc60d1200692029a1a5892866523880b9980402cd11698a09008004b24a0cbb8504395c05b578439001c8c0c8020649a78ac4c259048ba83ca40ee352eec09968de2648e488bc9124c7874c9e5f740f421000e1a579858ea8c69d513c0c14652f4a8585a602ab0a2307f408a30a963508c734107000418241c6b83800147713a04642ceb0190a995650ea2c510840c75a3313ae2b49a64ec80d62d2140a6000b32508a5e86151d4292498504c7e99edaa26862fb05088c5ec562d1701005016300241c10289ac08d052e76bb028042239c488901bb209183d0833ea038b4a02b4d14fb98d941ad118ea22d421881847289811fc1310658b097817b09061400c9ebd059032c57461e33e4f63e24043442341279a78bc8c4284a0730678715a5442ca5411d5566210038118080c504ecdc97cc0e62ab9aa010e89100250488443b042107080109a44e32004700455873668c5462bb11364087400600ea7b76f1b665844eb51e2ff9c4250d74618a3edc6479f505 : Nat)

theorem tree_8_03_zero : tree_8_03.getBit 0 = true := by decide +kernel
theorem tree_8_03_cov : allCoverEven tree_8_03 8 11057 5525 0 = true := by decide +kernel

def tree_8_04 : Residues := (0x4a750f99344c8c511746630201e8611084440e81b0c1884d8f8571f065868128257baf3321090342db519b56aa3dd512b09e4002820584a1c62ade47454b3061e023145667118b3882b5d60311472cb19680440eea2227c3480c0ad00d80c042e16c4c580f8107a3a03817c11960d9dc85f4712f6e13b018fe7380c96b3355b443098866be4d0da2044c09cc870aa5c98c34f3316d5c39460622b136490907e0143294139e50a460d7c0004d2e66dfa71a80e479515400436299d0a24d92247baebbc5898431738b26338380a3267e212661f2aee3ad821a1305a50799dbb37cec048305c87a445155a1a16503084b8b5263a87895121c719c72158a1abd26b4ee33a8209c99c387541014603f308d4024551888dd044fb8105a51cf2c2ba3a02855a62e7f68c061f10c810c5c10aabaa526f534664797a412698ce4f4911341493420a0069488dc81e908bc01f7b1841000001047076621190214a4ddc901609554125089941202485e244293e89639290a699006c5890631069e30d124896a997e4a306832215913219c05d44c0c406b26c884f362c33348d0cec042024060500e46032e7ae98c16a88ca598a84707346d803d2f2d225eb56a2595be6832a2e8883830d860000101a9419906958a155e109312af65c418105bb22883561664470646c54c409accc735a2ab2650194c86ba1a8201b1c91b80c000c2494218004f4ea205e8908241a0630d7048698a3280e044682ba23ac40b23d0b78572c0000272e87923b537e956c344c3acbe094e6875c63310854604120892d6f240263c385a3e9d221998ae0aa70215736541dbd1d12065e5b4a255415fb9c0648a59e50d92c87fa0c58ab051806e815fcad67dae8605210603fb9b0242f6051210e9280088909000606e81281d008594e4ac14532849618096cc8041c8d43586d8c406c60b744ca43170534b3c405ee04a224cc7810825021675b01989a9f5e0568fe206d080621b2444e0102178ed52f3404526d578e505229802a0c15095a10a5a0013c761887000009eb908a61014523b26424800e542fb0f881870d8020fce07cc22af1ac842b688118e4d044454398c63492c29294e5d5cc0085345a0c6a640d403503846484109829775a663568c910f0a416132cb0502df02010f7812379000a04959042010e17d91800555900e96e81cfa13d1408c4154d1d510480e679c000765284440e11688119033795298260110009fcb0146712531480363049b4260f81fb1006443b31be91868403285905dc0b44a4fa06a2518c61316c038203668800894334800b01aa9261b03a69e338448598060c2899a6e18f010946169dd1bead82c522504b43fdf605129600682341921f2c1b70454b868501f9c8286d8785e9ad374604834b00120493c1ea222818902261601ac065ea8cd7d688f888e40a01094002535391005c0cc018826a5e086c9210a0520431ac52c952b1c51150b5c1515c0a3aa01521161779c18021a44468c86654153c6d109cc6e740d8bb8e61c084320b28e4457d0442212651b8123d29c2930aca0980181e067f09add60a26be2c1082172ff2713674548d6a60ad0031063fdd55116f09c09801d10ba06657f54909b2c1152c19c550d3008500820402baa0748ac6e13a72481404e84f2587c8c003f401a30054280413436c944440dccd66d00268e75e48090e820f24091e2e61c0c8986d851c2ce9bd2d478fe4d200a0044ec9a4aa11dab2ec40c909cc267c3d94041221a017024030857d80ded93a35f51f6a5080208a143ba149928c64362d381c3d14a70d55f1b4cc95885a4467285123244710690aa025e7f8604025190034844e67b848110024488f145831e0f11d2b0ec1812c74a164abba790352bf34c3c0a071d1a80e2109f0fd03721c03987550c1cd21ae245d1a7c282060c9082b : Nat)

theorem tree_8_04_zero : tree_8_04.getBit 0 = true := by decide +kernel
theorem tree_8_04_cov : allCoverEven tree_8_04 8 11027 5510 0 = true := by decide +kernel

def tree_8_05 : Residues := (0x24419e50344040106564a194480b0520c24209180a0405b44a16192692fc0c2412442345155a388c525222143888cb4880e23330141c4f0b020e2431a39df92881ac038222146d391044a1445be20800851cf1198706778654b5b0a0278063144ecc394418b7332ad0ab164c10c24906f02e467d56c866822990002b990267708cbcc870684f0a03a2cd6238ab20c6021f88d8f5219a0836224f192fa027454215c92b20902751aa1933ac641ac612282330d08aa062095764070c3552033bd94ab610e1560fc0d30b9797120eaa44249338db51f246a54cc028c1258cb5428ab13062d45b4818a0e860400453cc002e62300638229588402851010584ca27300530824d8f21062b28c0b9224640c2d5669260828cbc59d3a4850a86050065549e0c243d4200909869056180c682f38835a24cc596cca680082237e052ce4a869caea9c4e54c3348885045d81589a0d91a7310040609601d8b80406082800200ac861511a158f21602b408f0d10260b6a0c4051115740818416d3149166e814b53922d170a66d20cfb2a2b50614301123220e74232cb814c191a269939a986892392c22044aaea2ce0cc4b09cf0ad6e246e15c8e540acaa17b5c0224a508f600206f0c1a27b75e245556f25515082822d07a41e24e6984216f4a0e1d04200a536da0c60f2f53b2321ba2ae1c1720c53b104c881f18d313e0b4e089302353414d84cda822aa80e1864fa2c02b942403a1b94505c7963e04a3f008775818f00c725fa44843b473209873acaa5689d222a0a171804441556ae34082187b8124e80e952c148b8e2eb8200450561618c209e3027841d01a843b0340c8bacea6640456a0a23dcc44e04264821e6689fb66145ddbc70c29796478b928d8c5900c5281760419a58029dfe100f480b52f0940285253e6daf045c84031aa8893291c4c070014f508a95ab9700300fe1c1020ae2254462c01692120024a00eef1112c70cbf1e67c84c7e2210b140d6a9b462d1a408b40c971a878836745293d837eef409854108d278c244e5a81226602756847e90082a785d10a0a4b280e210a5904d4c40b65678402201152109122a30e8a1921a628b0513cea58932070273d046554947446864665082b0f201cb042ad31c9e1c105ff42e975cdda4200289656049332965755a30edee8063c064f0b16a460021db4ce482312983f200fa5a9b430d065cb0eb3567309144fdb020c81566c4552005089bbe1497280e695aace690be5de81700021bb9bd390016946f3ada3b942c04c803d2126f85682151025407689124e67ab893a6d5c008c3c2952ea91b0d0f29021ca84a0a0232424e54191f0450c1c42444c5b140487aeb8d0029c03321a245e701f7cbcd34c801a65c8d890260a0418a1878ed5448f1993cc44d2c0c10010c1e03a44135c422f988d5dd9a6546fc60c4383ab21c4a03384138b0816f549d034248845313dc308eb0728035f2190a85a0d22ac28168c14860099c5900e5213046e3491a0d0290e6a7c6d09906a2004d0234534605ddb0f853842a862066d4bc61083e79ec256010c4892000735a58ac4c90e030d4c680a5b24e6c8118f5cad45a91ca9b190782dd4bae46104090b4cf8a0a87f8e10a04c46c1004403c2f041059e2ac9c409a4545f4c22525494140376a4e1468526837ca2c68905fa4c60280e1c1f081c9c10524f83c552ac2e4cc197a780037369d304b205481962008bc41c290a48058498269863184f912d8060402f208540752673609140460006685294284f08418883002e1806d1c9c09689d58fc5685ae80240de54a95c062904000ac8b528035f5284134d604fe414975862b5e514b255724ee8897bf861002648a138419fe9e9cce9d50a01f4502a72b18c89367989222102a0080f8a02e948b14862e840146a187230f7cb0185d27f1c080dc0d847 : Nat)

theorem tree_8_05_zero : tree_8_05.getBit 0 = true := by decide +kernel
theorem tree_8_05_cov : allCoverEven tree_8_05 8 11047 5520 0 = true := by decide +kernel

def tree_8_06 : Residues := (0x494a0772110005b161020863495808500009142fbb1044833ecb1c4b338580b6f8038d9841a90a22c5b50cd4a3239f445651d246909878160e6266856e2075213915082a85bb4748af246f52086c01a246bc8488c440811a6c023e80c2b4118a408fa3972a1e166e937ce5332612418fce2633e3229a6008a333319e088a480ef34ffd8a030d0102632d595e74546c3624006d308227a417a29c03800ead1c5c222e9c876b5aca0282614c014a580b54461432054110300dc622042c73c398870f095ce602245064dfa07a0b04700e4d2e15885a0a2ce154302fd571f16178461029f5f4801a6313711d03d1683cf10c1c8e91c7b2f078162891023f900b8426dc3461efb10d0421a1998a3c78dd04a80904410c0ac19793800155108a9551ad495a01840a8b42059ea48340f82289187c2404e0c4274450130950331133940504c9213a240b484904a571133a21114029000123341a29584599f2a829507ae806b9ca10f196201d2505252123b5618a01c2900b3c1524f438515002e088328032312123469b0a40933195c9d6821b52f18d3e82434f5d444d590908420110ba104390686a588626c0330c90489a33eb3700325008801801019c24808bd6884e02429460041bde152036b5470887303e24c2e92207945f31b014b8061f41e6912960c30e39e90984f9e9438c5ed1a4caa084d4f01ba8c1aa4269f08cb480632b4c8394d8004e974a92987b23d8564918bf4486c7ee14261ae5901803c2571c1733899741004a8a34d30ca14921646002c221cba6bc31774184d7a577e889b71193973ba5e48b4dd66b091c8ac8005aa51833a441500e8870a461210f1c08cd0a8d99d9c748c4e9484d1c40383c294310c44ed0d2d43b811dcef40ea88a8618cc1f7308aca5d409a858ceebf606e21c17a568a4388f89788c486fe00142b084c47d97812c5ad207345e1d4c7b253c4adfa1c2d5108b110e3800342125402b2a4ca9602440fc656f0a71680bdb61c01e431500380de258375cc8e5681f0e65002022606d8a04af09145156652411870325b92142c715d131cc7a539c4d22740a083031229e91652e060dba66de0ef4c09a9d03a842208474b29153c7636d0990a602070605a4900a10091f48497b6e13c68054b92071500ce1e4f85302811b6404de97c466409988b996390256a564109036d30c308c305a1203d040a1e326d2980388053a2198a0010847ed283433e918c9234302d6793ec88e53ea3a08954739af61810cd423be1305b9c6666d974629998125c8cece283a188c290c33b238ed48a50d9bc020092148e390da41d00c81eadc060026e11400a4051486adf2cb1e6441043154b610c19a60812ea1142888260848806504a4b26e0cf9947f5fb0423508209a049742529002c41041e5c3a4c723412a52f48ac7a4d1ed01ce0e7699a00cce30c0355dd84d114f99128706a46433e9013815c1abcd63072721ec2c4c3331b058866fc082554d380a00121285e751a34abc7948167b4008c79c12240034800c65c63e0a8e9f2aa2ba6a22c5c19805ecd080414aa6ea4d591c5f4d1955c644080c30486174a53c3135d43e25cdc2201fc64a004200c8fdc00b51082284d020940c4010bba0d0081e28645242c444be9b3025d0b64793d2350b9517c608088676052a8fe42564ec3ec485ccb693a74d80a527b7081035c4f014002c368a4802e026333468c261143a6217218fe3331510693810a700100a0c124d0aa67d8b009360a04014221169540228a10113ae8c0001231c60200312143a60f3627804321612ae87e0fe1513c550048728564466dc70e0a39c245723e7cb53384c710009822ac0c41492b6d5853e819788e38a53e3210e86e2e218dd20898de4e0b2b8c540504880dfb27202128561201792134829cea01f2a934b4a485b02b161288876644c5feaaac857 : Nat)

theorem tree_8_06_zero : tree_8_06.getBit 0 = true := by decide +kernel
theorem tree_8_06_cov : allCoverEven tree_8_06 8 11083 5538 0 = true := by decide +kernel

def tree_8_07 : Residues := (0x5bfe2e1cd880714120320184a520af63127a66e80c80da46a80a4112d0f6000f009519022428513722100204bc42f45ca90585314191a91080e6dd96a0c32f0c5f2278090b25426a875ce016400216dbfc42461c185ea83d20a02e75b900e6482992205848a45207018974ee6032e584862791e255a2aeeab42d52932c1638432c22a236469584dce1c2c083d4d70003c711c1702a59a380032d0828568e808adfc813011c47414f2d6bf2530956294930d00ad5f000020184a4f0112a6f900230dc38f28cf7210db4720a1805c3c6bc345401d2e23c0e7aa1ab8c5aa05b4c7908b435cb406143213b45dcbde1109ad82c0908e8502b9a700e2c2844a1040aa88046214385ba980660a2b29d8316231e76cf88c621ca22300944430e44d0834f51001d699e3297c86047914002894b50ccab0f1495e01dec9a7a020c79d010e075883825c5103c51354a3e4b4cbe01a7f2d214755a9bf63c4b405aa51b00f404b02705d890fb68cc9ae501399c425e3b037900c061a457c450430728a261f7d00ce610200dcd3b0022943a2bc688d7f41c25a02420e4e774a0e2004684184294c485a02355ac15c10940e9704960c0226201fd23129550b551c7c5040d13ff6403724d2086f185015439c5e218ddc114b7a1d2220b8d19d8b60dd20bc6d1d41c4802c9c9b984228ac899b84e8c15c4e4cd8a6686eb0164e8016287932ea0963820860a0833cad012441c14895a18228c180a002051ab22830451c68b0ba8c008cc8ac610e22890502828459c2d1208029512cc89d52148016009cd1228f71a630d5102ed09021a0d2954703e500c2c315756226ea1a65aca14f2830026072046489114031005924c86bb30350151c2b289ee01968d238c1e0754c0970b00da0c24458274e04185b98111460762a9dc69802b2ddac89c3c4e7c9bc2c8d651309a152a42ad04007a35701481d100d670622a4a08a801894372800698d6b29e6d415d30045530a20811a9a0bc0d42fc62e6631ea02ac9a800063b9b161b31224000a2048dfd524905dfb036a0013f442ca4aed04db2e6b6381333d40c54686130e20e5196610328888c8fc21a6bb9c2922a5a180a019dbc7cc94180b4581b3021400c3c5f3a34aa8bc862314c8b00e39a42613308115951992334402b8529c9821b0022224f8e0ade0c746ac43d4baaa11872b06a3305490b23603f43a0d140034f612eec6f2684941784610c16202c40a8183530a806b310a019446920b862c66220b25dcf6984250a4e4669ac387452893c094ac28c0d2309e804fdd4b618614907010b4f019755c610c385c4540028421411a7f56c480edafc2c636995e440b7cc3c235698cac4144ec80638d44fc88a083d6ba0c41dd629eeb0c0d5aaa385a4c50112ac6089069d8e0044e69647947b63529800044010fc0d80a8ce093c45bfc9245853ce1601c68144020d0b0830883ec89431e5c290b1187311431b9a99225cc00274d698327e671edf0d476204040a312621086080f160ea50a9ba9a2bdb0508e374e1f6d706c2e30a820244454805628efff00145ac2764d00e0a0382145185a00d93905225520122c10607d5c83d084182974d75860780a68108056b16621a14a4d6945360226da9df2a5b824411c1315f238955bb0024c16d298428f81989059789946a8040286088034c708a14b8d5491002c70d15f0214600542c90c2613000800c127da0185960f5c4159b6c142748d432091408587601192cdf43214324143f8cbfe02d8a07c91205000185a830dac009658c4420c2622028066208d0dcac5b5a2148e003c82eac4208666b0b879f58f6900441fa6c3c7e2887ed400e501122e26407c5e3542626eece2cc306c210cf4803c4202451515daa2098d8b4d912db8c86a000be5e0608c4048158b590cf38d5300c94261142806620eac3aa0c8005208350de332112aedec10464113841c223e7c11141c282be142260c115 : Nat)

theorem tree_8_07_zero : tree_8_07.getBit 0 = true := by decide +kernel
theorem tree_8_07_cov : allCoverEven tree_8_07 8 11279 5636 0 = true := by decide +kernel

def checks_8 : List (ℕ × Residues) :=
  [(11003, tree_8_00), (11113, tree_8_01), (11117, tree_8_02), (11057, tree_8_03), (11027, tree_8_04), (11047, tree_8_05), (11083, tree_8_06), (11279, tree_8_07)]

theorem pass_8_ok : filterTreePassMulti 228874285238693708422878647456303 checks_8 10999 2 1 [] = [8, 9] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

def tree_11_00 : Residues := (0x1ce7e6e7f87f1aecfb3a97af2cd099fa17e58af66939fbf1748ceff9380c93fa93fc96a77c1db975b79fbecb7d31e2a1374b7d1b486ff7eec7aa75bedf17c3fb68c7db73e9c9fe5c76f639db6d973f7ff5b7a77ef77cd35accefbda5ac9dc2275729ef073cf76f2bf1db72b40f977eb513de93cdefdfd5dfc8cb0ed534adf38e7b9cee7b8b26ddfe49d7ef95bc3df6293ef167ea3633cefe75397b5b75797ff3fdb3d6d7dfe5cb4f83de79fcc9939de39cd903ff71f771aff5a6440b4ffa19d4adadad197b6e3f7753cd71bbb6f878ed8de85c7f76b7fedff67bdfff799be1efe8dfa3ff4fe83febfa8ce8797977bdfbbf2afa4b9bbff42ff0ef5bf7dffea8e8e337cf19fff7e7fd5b5e0bf5ea05f37ffcd61d9a2b1be65e7e8f3a9f361fc7fbc7fbd5f065b58d6fdafaf9bce9f8714d951b7b7d213b5a72fdf170e5d7a78d76dfcd0cabbbb7f5fed794faafbe4e9b3fd0b7fbabb897dfbeea7ffafb71f945f19cda968651b2ded77355d7cf718fbde9f57a7358fffceda2eb64b07b7fd3abbd64b053ea1b5ea3ffbcf2bff5b557187523e6ff712464ec4f3dffa2d7f46e72677dff79f9ceb85d9e8efefbdf6def41d9f99fedc7d98d61e3a6a776be2f7424557f7158beb8fffc3efa9d7870b7e9d2bdffaa73d8097fdc27f15adae3ea9c12fd2ee635cf53eeeb50f2bc6e3862badf4b77e74b17eea73f9e775e71e0ff6f8d53ded7ff50bef75e93a7ff44d450eff4ae82a5afde5c3b589f5fdb5fdb7767a19dca5fffffb03f3a1fb768e29dc6a78c41f9d77780ddfedc1d740cef37d2a93f2b7bd1bfdff9f739d6cef701c93cd86f6fdff557fd2b2f701dacbcdfecfc3e6df4569fcb377c7d05c3d53f7dff94e683ed5ffa07095fff66bb6d01f72bc4dae7c5d1d55b84e1b9fcedffb7635e7f9e3432a7e9fd7d815ab9fbeff3f6f63cffe371bf7e7407f7d53fdd37ffd31f7d7b9f89c6af9c84e7d58e47e77afbe32fffb2eff2afbf80b9fbf63b1ffcf1bdbf3fdf7e756a06fafe5f9530b1e7f9eb1bb7fedcfe761c876aae2e8f9d6c8f53be02db759bffea43817feadf059ca7fefbf2af0e82f8fbb34fe5a8bed9f0fcdfecf4d6e03bd352ffaabfefdbd86cf24e03bdcdae73be7feff62f7b53f2552fb3dcc0bae0edfeec07bbae7e08c7958ee51c5bb7e173f037ffffe94ee6179bbb6feb6febe46b70e9efd69505d4bfdc28ac8bff9725ebbdf42bffadef2ac7dbfc1e39ebb9e7f395dfa34b9fbb4bed751871d8f53c2b5ddf2bceb19dd2fd20e55f1d6d6a3f90effa406f3957fef52e5fb4387ae57df0fffc75f46a3bfaa890bbd1f5bb95971e1ac66f8edfe67e6e0bdedbef7dfdc5e6e875ce7e7bfefb9939d8bfad17fef3c8dc98923bfd9f12b863aab6bff53cf7ff15eb615f28349af7572ffb78349b5d16dcfffc6b397abe5ef7c63bcfaeab3baded362985a56ce63e8a7e3b7d7ff95df7efa477577fb42ff365c9f7d57ca7adfebfb77754c2cfedbac797ae9c3a3efd396b7212fb7b62a6ca387e5cf67d7d6fdac6b6983eaf7f8f7f8fe1b3e573c5f9e99f635166e1acfffb3e815ebf41eb6aff9fbffe63cfb31c5c55ffefbf6bdc3fd0bff767497d53f77ef7ba7a785cc57f5ff05fcbff17ec5fde1f667bffef79bfedffb5bbf8e85ec6dc787db7763acf2bbbf1db7a62d6d6d4ae617fcb408996bfd63bbe3bff026ce71ee7264cfe79ef07cb4e9fefadaf36ff3ffa7abb6b7a72b9fdcf31b15f9a3df251bef0f6a7dfae49feed934779dce779c73ed4b2adc34c4feeafefdecf25ef22b5fba7c0b53b6e3f53dbbcf383de53ab910ee4d696f7dccd6b2cfbbdfb97b6bffbf3a6db6e71bdb8e9fe4e5f3b6f8c5b7f0fa3edf6b9578ddfbfd84b62fb4bb2151e32fb4df7e7b6ba76e0fb95a4ff257f24c0727fdcc4ba3f7e7259bd469fa17e642cd3d7a5737cdd63f87f9d9f9cf : Nat)

theorem tree_11_00_zero : tree_11_00.getBit 0 = true := by decide +kernel
theorem tree_11_00_cov : allCoverOdd tree_11_00 11 11057 5524 0 = true := by decide +kernel

def tree_11_01 : Residues := (0x32e07cbf15defceb770f82e78efebf98bcfbae657b5ff7dfaf3e3db777abecffb8bdf7efb7c92d059ad27ffc8c72a91afa54cab02cad0fb3bffa873ffc586a7fa0dd6efb76eb230f437767aff193b55febe7ee9786f3fa97fefa5c2d7a8cca7bbff1e4f1edff3db7f7c6b7b5cd7275f7fc9ad6dfc7337feaad43bf5d5a6a73f6b93bfc4ec9669cc0febbd492479a377136b97db5bfb60f1e73306f76a3cdd5de6bfdf6e7edf7ccfbaffdb7bdfdff2768b29bc4fcbdd3f9f69be77686f35dfd7ffcebcfed9e3b2bff834371bf3c3996e7f9d4ad8a3546f0e229d623dbda99831dde9c7f6deb9d96baaab7ebcffc9e73769d8ebfd6d0bf2bffd9bae26ef5f98e7fdef9b57ff33fce6b1bf1e8a1b3cd91bbf95a19e9e4babd9f7d64ffd5bf78ffc577a6eb1cadfff7ddca27ee4f8399cf784bde9f87e5f7ae63454b1b57b36fffefc099d77efa427daf52e19cfbf1d3b8ffa5eeb328fe6ff9dbbf26ff7c3577abfd6a7f7ffb187ff47f5e7dfbfee36df37cc14f23939e5bde03a8f7efebd0d9f72739b66ebb33dae7a549fbfc9ddeff7cef33788fddcd522bcdfde693dd565f9c7f80cf3fad87af16bf8deb934df696fbf39a06b773873bae263a83e76d8157f6dddcf6dbbedabfb4f2f7f5fe5ebf57aa53d2e0fa6d31bdef3cdd38da197feae47d2ef95fa8a4243f02df525de5f790fdfd75dc6ce3f9d0bf087f59cfeea57bf15e99ca35875a7effd3bd7b03d7fb76f55a9bd3fbe35cfe790f662fe339fdc7ec9f6dfb6fe54fd1cfdc957b997fda27578f397ec37be0d7d99ddff72ceb631e4ddc09cd47bb3e7eb904dbff97583ac3d299cecb07bf4dd6e3b57c00fed36b5df2f3ededbbea5ba029fcf3ac6b76fcf1f7e75ff1df7f68b77d9f6d563353b7ebfd140f694760e4e06a3ee8fed57ef83b5d8d3dffd94f9b7acfbe04ee7abffcc6ade167a50d2f7a6affdbfdc3b193aae15bfee8a63c65177fda8755c98dc3bfdbff565ef4b0a5e687b5633ffd5e77207df35ed9f29bffbcb1badc1f7eab7f177c56072706e296f028bfd7edcacc6ab6f9beed16fefb8ffae7ef8f3f6ed635cf3f9405da57ddb7b7cf4fbad6cb7f003eadc76bb2fde0d373994bc35c1ae9ffdb209d7e7cdde2b3903bb278c6d734effbb99beb07dec37e9cf1eae45bfe99dea93bf38bf2a7f6dfb6f937e3bf9cc7f466f09e7f3ac7dfcbd95aaf6edfebc0debdcbff7e5ae1ac53997a8fdea577f39afe10fd0b9fc7363baebfbf09efa7ba4afb40fc242515fa9f74be2757fe985b1cbb3cf7bd8cb65f074bca55eafd7a7fafef4f2dfd5b7ddb6f3bbb6fea81b6e7c15c6475dce1ceed6059cfdf696fb2c9d7b1fd68f5e1b5fcf301fe39fa6abbc967bfb3d44ab3bbf11eccf73eff7bb93fdf92a5e75bccdd766d9ce4ef9b0bd7f7ef15c07bda79c9c4f2833ecfb6c77fdfbe7afe2ffe18dffefe56bfd5eeac3eff64fddb9ff67f14cd77a5ff1dcb8fdf39874af5be425f7eeb9903f7fff6cdead8d2a2c675efa7e1f97bd21ef399c1f277e453bbefffb538d765eea3ff1efdabff26bef9bd5d2797985a9fdd89b3cd85178fd8d673fccffead9f7bfe719faf76475d9bffd4fd0b6bfd71b96ece793ff3d7ed555d69b9d7b6fe397bb8c1995bdbc46b94470f62ac51b52b9fe7699c3cfd8ec2c1ffd4dc79b7f3d73ffebfbacf616ee7d96f9fcbbd3f23d94d16e4ffbfbdedbff5df33efb7e76fbfd67babb3c56ef60cce78f06dfdadbe9d6c8eec59e2492bdd7f03396693723fdc9d6fce565abafdc2b557fecce3fb6b593fefae4eb3aded63efedbcffb78f278ffdde53315eb43a5f7fe95fcf61e977e7d7faadc98ff5e6eec2f0c4d76edf76bb05fe561a3ffce15ffdcdf0b5340d532a5f58954e313ffe4b59a0b493edf7efbd1dff37d5eeedbc7cf5fbeffadea675df3d19fd7f71e741f0eed73f7ba8fd3e074d : Nat)

theorem tree_11_01_zero : tree_11_01.getBit 0 = true := by decide +kernel
theorem tree_11_01_cov : allCoverOdd tree_11_01 11 11047 5519 0 = true := by decide +kernel

def tree_11_02 : Residues := (0xe287ef263b3e03ac0b7fff5eed7af98f2b312f0fdf2d07b17febc952b838cf7c737f93fcfcf1d3a7ff77fef78f6e9ee5732ffe5c7f72edfb76b9b6e6556b6dde8d9ebdfe7b0a91be62b3c9fde96a0f46e6ddee65f5d25a81cbfbfffffa2cb871ffdbab776f66d6f3632ee8477ffeb79e4d1706e9191dfcffbdde167edf47736b9dbb7e252e4f7d4b64fa57165bfdc758badd8af1e5fb79f56bf2f7366d551bc6fe73938d5f2a3afb9bfbe8fa97f19f3bcf6ffad5dfbfeee6676eff3c3dd4575c0e1eedd9bf9faef111477984506b3abb4d71eb457e32d6e0deb09e3c64e9baab89f7763775e069ff7eafd4ee5fd76de3276ed3b317bdcddf7f3efbdb38d1eafde977f2bfc677cbcd66b3b7dfbcf61b16a27f8f6af37c7de3bd0e95ebcb674abd79b062974ec6ce28f8bcd5fc6a15dfa5abd87f7c7b5eea59582186f7b270846d4bed6c613e6db69bde7c4ddf7c7fcfacf3beff799ffdc4be5fcbef7d5f37effedcf885fe567bd13de9fce71b941ad633bcededb73c8da67b678fca604ede7f2685fcc9df6ddce6c50e6b6d5f7fce9dafcbbfbdcc5be897fffc5aa756ab74fea7dd3b2dff93cdb6628fcbc7f51d9a0bf3aabd2feddff6af8dae9e77f5752f87e1bb3ffcb1afc9e7ee6ef3ee6bbbaad331cf7bfff23aac79f08e96ef6c7aeac09fabbeb6bd2afed3f79efb838cea7bc764f8af2b96dbfdf7e85861859ff7872e39fdf94cbfe4e6dbba7e36eed4f53afeeb7577d7567a035e6e67fba4bacb7ca7f3ad53f7bfbbdcda9f8946afd5ec1c2db2754af584febd561477771e212f5cf252fd56c726bb95ffe58ec6ebe7fbfe71fa67e329d111aed6e77decb9ed9bdfbd017d6d771cf57f7123597d7179dfd26b7e26f7b3e4949aa55f4f7c7f67cf3fcd53923ba5165e3f5e4a8cafde6f6bafecdffe758a18bef3fdb6ff59552bbf25ce9f0f0bf483a0f6e4317a7ef86fc42d05ffd5fdfb27dffef937efeaffe82d08fd87df97a309dbc1704bf43c3e5ce93f752aa6bfdb6ff3df46146b9ffecdfd75bd9efd4c549ebf1e9a29771272acff3cf9bf8fbcbea9564a49f37bd91fb592fee7a3afa6b123bfabce3badafa02f7ef66de74defb9dadd6222e531f997e39ff7f9f5d8dc69ffea775938daafd293cebd211e3bbb8a1aaf5fc86bd4ab936d0e0deafd58a47e56cef77f7bf2ad73f94fb4d74977f99d9eb0179abafbabb5dfd72bcadddb1f9776d9c9ff4ca7efe71d387bfe68618685fbeff6da753d47c9b8f795cc7077de7bf2dfd52f5b5f757e40d5d78dbdda5c43e78d5713fff7bce332d577759df3dd9df9e4fd634fff3761f87d2babfb9e5d6c7d5bfeedfd2f5573f4166e2bf8f4fc519b6cf27fed372ef95fcbb55ab9568ffffa45f68cef7f74fd6e5cffbeadb59c28d9ceedbee4cfe8593f9edc8194fc79b7996c4f3b6dedcf731ad60a7639cfe5ef22f79a9fe847cedffdfb3eafbdf4fe9f48effe67bfdf73cd7cff8fbeec8f9ef65b6d9f218dadf4ad8843937bd86106a695deb78fbf86f5697eea158feacf47c51cd8dcba518367af54b9b4f5ea5c2f71ef8fb3d5bc7f915a361bcf7efb7359acf4fb98ff53fba5efd5e2c736f7df3fbeecef7a3372ddb931edbafe9dcafd5fbfe581ebbb1bbbe4755765c98f1e435ec1dad31fa8b5e3acb75735828867b8a223dd7e7f66edde1c0eba8aef0f3fddb999ddff7eead7fdbcf73e63fa57c5f7f677d7153eac72739fd8f62aad9b3bd3f5abe7b7e9e3d46ed746b8eff69a3a97c9b4afbc9d291fb76e75b3b8bedf9a1eef7fcfee2625d83a2c9e7b5fffb885dd31b3dad9bdbbb576ffe3874d17fffff7f4e05692ebe99deed9d8bc15a5efe4f3519f6254379fef5e6c5eedb5aa99db675bb7edd3bf8e9ffd33a9de5dbc7bdffbbff972e3cfcff27fb38fbcc70752a4f5ffa3782d3efc3d23353c67d7addebfffb40d701f37193df851d : Nat)

theorem tree_11_02_zero : tree_11_02.getBit 0 = true := by decide +kernel
theorem tree_11_02_cov : allCoverOdd tree_11_02 11 11093 5542 0 = true := by decide +kernel

def tree_11_03 : Residues := (0x58a6dff4973715ff079f5b03f3fffcfc1f755bffbffffdb366d897e6625fc6e3bf48e9cffae9bf4dfa6ef64974a7f93c51fc778e6ff27127f073b72a67ea1fde76f514bbb733dba8357a6cfe4f2f73b08bfe143fefde7f5deb65bfbea8ef8937d4289f7de7ac180feadb7f37f4eeb3fb1762348da93dbb705efbedab6fb36cb46dbbc47fbf9fcd6a22f5fc57aa576f9df6d9e7fb58ffbf71bf7d5ed6f7bfe66df85aff7a77eace77d7b7bdf5c5f337ff902ef2a64ff9f4a9fffecd5d3aef7d780b6f0f8e94adfb12df31faed557be8dc5fdbecbfd9fe1cff89c9a95c7bf357f271eb57ff37ef572254e8f90da56de6b734770c0c2be2bf7be4923ed9e817eb44897a7e55d5094fe86d15de865fed757ca6bf71bfec1f8585e527f2fd01788dfffadf1f1337b54aa5f5849d6de6afcbdbfff5f79d7983feeeb39db093e2e60f3dfb8fdccfc8d4affdb3fd9d6ba5fbdfd9ceaaf7fd1b279ae4affe3dd9793d0cfc1f8779dc853621fa195fb4fe746febd9547a37e376fde806e2e6a92afff8c7b3dafe6ffb16df9b72a1ebf7375a3fdd8bffd75bf2f50bb9f47e24aa6efe11f5bfcff97142b432bd2d729eb16d9d760a7e7e4ea0ff8fa32bd6ff6b8c6f4bfe8ff6ddeff38acff3cffeee5b3fbe16acffbdfffeb7c07e9d25dfc2eb56bf0fe904feb3bdff9a784eefef1bfbdb1e6dff7e6fd2528fdffe9e37b597a6c6aee9ff7b9f1dbdbe1a3fd119d7a78bf49dd0edd1e71031bfcafcf9ffc6b3d6da4fefcfe621bb5cafa2bef1bef795ee99ea3956e736a8f4acfe5af992dbc7cbe51afffba9da1e4cfd5feb6b9eec5ff9f676a300f7fe18ebdf2edbad6adfbf358eedbb7d6ff77e5f4fffda37ac6fcf99fdb47eba7fcebecc6df97f73e53f1f7965ded1ff7bfdfe7dfbc6d9e971b961ab6f83ba05365bb6eff1619d061dddf4fd6f7c1ad4daebaa95ff1b73db7bc4f57e7ef5a7a57eccfbf25dd9318c9bba4fdf337ea5e5af7e7eaf23dedbced8ffa955d75b2b583ef6bf2fbbb860b9868ff76dda6ca05dc1f6d5869d8e979b63dfbe7fbfdeff8b7ba69ef8fca7cefe9fb6337d73fe5d7e2dbf99f3f635ec5bfff2fa7eeff6beddb771acfdfb56b5db74fbd7187fef00c56e6f9ffa3779d6d7fabf32785b95dfff58a7d3e3db499f5a7f352f156ce76a9c579977a9ef7d8f7d45f53add8467f3f7f25b6bcd63ff9f3f53fd8c08e78bb70bb92fd1e5eb988bfc587dbdb8f9deff97756365e9adec797ffbf14a4bf67effb678dbdfd8f7f7721e59ffbdcd7f2097f0fd6ad743fba4b97e03ed7fffbdff35687dfcda777ff3cff351cff7bb6ff17fd2f631d6ff6bd4c5f1ff05727e7e506eb9b68d794eb4bd4c2d428e9ff3fdaf887f7655247e2f9dd0af4fdaebffd1bbfc5aecefd7854ed9fb68dff67f5bcde31fff549567476017bf6ec7ec5e2a9bd7f62e7f2dfa985f846ca13b9ee1f83f30bc9e9bbc7ff52759e4d8bfef55739bfbdfa5d6b9bfcdbff52b13f33bf1dfbcf06747c90db9cd777fc19eb9efafffdbd3f567b6b921afa552adecc8f8fb5fffb11e80bf4fe4a7a1a1f837fd8efd653eaeb7fa617ba8b617f290abaa7e5e9122d7e8179b7c4927defd47d43030ee2ced67b6a5b09f172a44eaf7ecffead78e4feacfde3a959391ff387f9bfd37dbfa3b17deaab75f8cfb48dfb52971f0f6d01ebef75cbab37fff952f9ff2654f7409ffeccfa3afbdedebee7357ee5eff5a1fb667fdef6b7abefd8efdff1adfe79b6fb9f6ea55ea3faf4456b3f9fdfe23ddb62d36cdf6d5b7df7a0eddbc95b12c46e8dfcd772fecfedb57f01835e7bef9142bec91f7157dfda6d7bafe7bf7fc287fd10dcef4f27f365eac15dbcceddd28af6e7bf857e654edce0fe48e4ff671ee3f8a3c9fe52e926f765fb2fd975ff39712fdc763fa4667e91b66cdbffffdffdaaef83f3fffcfc0daf9e0ffa8ece92ffb651b : Nat)

theorem tree_11_03_zero : tree_11_03.getBit 0 = true := by decide +kernel
theorem tree_11_03_cov : allCoverOdd tree_11_03 11 11087 5539 0 = true := by decide +kernel

def tree_11_04 : Residues := (0x9ff6bdccb5feeaceffcdbbfdffac7be8cff4ddbe379d5f52955ff7f4521d1fb73772eedb41ad97ded0badd7ae434bf7cc6527dfc363fadd996f03bc6aee81d50f34ef745e4de8df0e8a1bf9779ef9e3fb3c5fbba77ca8fdafbef9aacbffc76efbfdeb3ce3bef5ef0f3f5eff887bbff6cd37142f1f2bf52d0c574baeae9abf9ff9f6aa37f6076affbff628c63a5aa7e6ef7fc3efea6f87edd6dd9a749abca5eb5e677eebfcb1ff9be7addbcf1bbbb775edfd47aff24efa7fa02bfbd715eae6beedcabff5ef13c4a04fff317bb6afffefcb4875fa72d6effbf4f6bb7f664b6e0c4ff8fbece6cd3d7973a7fff83de197bfcd0fc2bc7db56c4bfb5986deff5332d3b9aca7abfd791f84fcf7cb5ba537af532cd76fe351bf67defb87fddff5ae5e8fef1f73af969797f9b5fb73e8db7b7fa3a2a16ebf79a22c772d567af8e081de37705c7ff7d56d0febeaf60bdc6986afed06fcffe9779f156f5134babe4d6ab9a7474acad2c7363f8e6da7edb6b5f57737f6324f5bb6b5c53927fb5fc4e497392f4890f259e9e7e974cd35cb6fafe950b74df08ba9677dbe7b5dbc7cd1fa3efc2b1ff63b78dafd336ffb85d8ab4dbe2cfb7b23f69f42fb6f3d7b7bdf03f998fb5fffbc9a7ee8f5ae837ffbfb3d3e43b166798edfbb4fd336f7f57d6dd5d8d5fedefafdeff99b7a9dfead3ceef6adb07727b763d5ff7befbabdaad39ed157ecdf89a92559dc864044bc398c6dfedfe4d3fbdcbf76dfdb793c2010432fd0f7d9a27df8dc5c8c0e3f4fddf63ffe9cc7f39d5f75961a8270b4f63c20fbfb94f97dfdbf8e9df967bdef3c377b5f9e67ab730ef1db46beaeff3620f23999fa47e70edcca936bb36bfb65fd6ad9cbbb734be767c5463ef73ff3a389e7ff6a4a0ee7aa7b6cbb2ff6e8483a7f64ef3f9abe839fd5c8bbd464bf3e7a649337ec6fffcf78e6e409b5ff9ff241ccdf657e3bde9f1e9dfd723ffbfafbfeb875ff7d7f7ff13afee5e3e5ef71fa9becce093fe7feb6409d9c7bcfffd8dfb3249979f3f498af744eafe705f567f3dc9bf970485dbfd374db79579dc1495bff9e47173ff3bdf18a8f9b9f4b3b774e6d5afe9b7f5b375b254cedc39f897e66713c11b3fdd5f58b6e3dc33b5799e7eb7bb0f3def79a7ee5c7f6fefa7ca77f7c10f1bcb4390561a6bbeae73f8ce5fff1beefcbf1c0c4e8ec7ef9166fbc2fd3082010f27b6fedbbf4ef7f2c9fedfed8c670f4880984ee6a925647ecdfaa2de72d56f577df7bfeaf1bb793b836d5bddcf2d5fee57b667fdefd7dedfeac6eaedafabfbdb32fcb77edc6799a3709f2f37f7ffb05d6bc5df964f7ffeb7c667f03ef7b7af3db7d0be5bf137b7cd1f6cb546e877fdb32fd6c7b71bfe350fdf17e2cf8f6eb79f6fb9a57443ecbb42a5fd7db4eb2ccba5f9e5e693c244bd273a49c8feb7f92728eb5b76bc931bfb3babeb5b6df96d9c7f1b38d2d4d4b8b96755ac9f574b22bdaa3e7ba5ffcfd82dfd58658ef41bd5f5fc2daafbff8e83bb1ee041c7d79aad3b8d1167bf5da151717fb7b6c5f3b7eb67fa7a5a7d73be3dfc5e9d6bfeeff877def9bf62b1fdbacd32bd7b2976b4fbcfc87e27aff5794d6772d332bfded866b7f48dab6f8f50fc2cff7a61ef07fff973a7af2cd9cdf7c7fc8c1db499bfb75bcbf7fddad397eb84b4fdfffd5b77a33ffc8148f23debff54eddf59d5ea3af7f5017f97dc93fd78afedebbb77763cf6ed79f67fe34ff5dfb99eb5e94f564b966edaedf87d95fdf0ffbdd9f9569718c51bff7fd5b81bfb155be7fe7f565d5d74ba8c2d2bf53e3d0a3b2cdbff77847fdebf3c3debdf71cf35eff7ddb8fff4d567df7d6fc54fb9777e8f37f1e7de7ba7f6145c3ec5ec9e8bbdcb3c2ae05dd58f703da66ed7f1b0fef9298cfbf4b09d7aed742defa6d60b6ddd3bb3b7e2e128bfbfeaa52beae7b1f6ecbfcc5f78d7feff76cffdcd5dfeb4cef5bfe5 : Nat)

theorem tree_11_04_zero : tree_11_04.getBit 0 = true := by decide +kernel
theorem tree_11_04_cov : allCoverOdd tree_11_04 11 11113 5552 0 = true := by decide +kernel

def tree_11_05 : Residues := (0xc1bffcc5c738b5a1ebf7adccf6216ef55eecd2f9a77eb1ad4b4fc7977d7ff9bbef7eb63355f1fd96cf0b7bc2337fe3d531f03db74bbbbbcdfc58ddcbcfa83df1af7afe74f6a7d5f61f59b3fd7fb539f55ba83376b4fafeae7ffaef35fc4df97ad3f5af9bd1bffa4b3e835bfe5798b83a63dfd95987bb4bb2356839ef0754de37a134f787b3c74b9bf7f76bd27ebdbe7e7d38ce6526e5fef01527f7f4e1f4f5bd58aeecd4fb0ce99aa4dd7eaa4893ecf627bcfbedbcf4b0ceeb7f36c4e29e2bd837edb7abe3ddbdeff431f7bfbfb9e0bdbffd59d8f3bf9bd99aefa576ebf6feafeaadf02f24de34feeaf5db7bfc59b8c7d1a8baf762ebfff5fd2544e8f3fae7f9a3f6cdf739f55df3b9e7ebf36ddf0e6b07dc6d9565d47b6bcdb7a9b266defb7fc99eeabb5d1f7f4f137ba7edefb1cafa4a927de5ae437d7b9f7dd5f8e6adfbd1d778fd864fcee864a6c9eeeb4d9adcebcd15a63fa66bddb1ff7ab7c0fad6aa3ebadf5efeb6fa353dd717bf5e6bcebf3722dfbb7f1d5f6e71a7d6ddf6ffd4c398e97eccefb5f6c775760d79f5d7e2afabfdb19e7fff2e1fee57f32dfdef82d70b77a85dbf1cc7ffce4e3b77c3fbf246f3cdfadbb5ef5e2c1ff34cf5b1fa3b73590e1ef74415e6f9d177c93c52affa0a14c2b4fb509f4b01ff735b67ecff84f4dddbf9bf97fda3dfc844721fddf7de117fff784efdf9547c94dbeb427808aeae15eee1928b2efd4b77db8f57d93bf1bf0b5797d5dfbe17d6af17fcf073def77ccbfb692dafe5325eaf2c1ad4fa5e3bbffeccbd5d976d8475ccefe7cda9f9ffcb567f07b17de7e68a53d588fc7832beb51785dcf3acf8c3fab1fb6ddbdbba61ecdfe9cae1375e2ff5d8aa8d5ee5f79a66d7ebdfb176bf1bff6f737de6bfbe65989d7ffdb4c5cdfdc9274d2f35e3b7eecaae7afdef36b5d54713f723eadfecf7bf47cea94df26765dacdf765e7e5fffba1f717f7e7fff9fbfa3be177ffe9f9e9bbecd6e9b993eca55cf8bf7bcdfed5f13bf238aaeb5b3defd79d54ddfb71eb3d2cb924efece8cb6fffae46699f7f59efb3bdbff63f5ba37ef5fad9967be9deac5546ebfd1ebb21d4e5fecde19776f6edb7e357f0c7cd73cee87a2b5f53078fc46af29459f9efa3783f9ab4ffe7e56cf9fdcceb886dba6eaf4cdfff771e97cad60d3d5e9329fd6d25b7f4cfbbdef383cffa3d5afa1f7eeafa7ab43f63f726fabc76fbb4afdd345261ddea1d5d440790b5f6ca4f8aa7efdc87bfffa21efbeefe138884fef16ffa7f67f6eecbc87fcdf9b6b3bfe034be42b7cb50ca1417fd528f24fba2e7d9ea08bbde1c26b3b717e36bccb3fe0d1ebdeb76d7ecf3d893f7f0fbb71c9cfff8ce3f6e857bb43ad07defed33fa9dfe1d3fff9e636ff57d51faebe7ac1babb8dbeb7dccdfa5c670caffdbeedaf9639dbeae3fb77ed13b3f5cf59ebf7a3aef2b17db5fdebed75f155ad7c0fb57bfe36ef5997f196a2cf5ced66cb5dde4d94985dcfc986fc7bae2f7ed59c7eaefbe77afb09d69ef925497d4e37dedf977b23cbfbe2eb755de64ffb7ded993657b6cf5b78ae9aa6d8ef8359c3eedb3f5f9e773eeabe73becdbf167f9d7f3c5c8a92febfff5d1bbd74562f8c7668ff7b6ebd5dfcb1ec93d03ed55fd5fdbf5dba97dd666f67f73c6e6afff6f41e77f7f7be30bfdef6ef1f57b6dfb06f51e51c8db3fb5dcc34bcf6df7cf791bcdf244955faec95665cc37cacddd46af6bcbe1cbfbf92a03dfe9d9299cc72f9f9f6f5f92f5bbfbf674b8f3787bcb217b1ecab83de705ab1374b77866a6fef19707467a9ff6b05f3497ff62f67d6bf2d7a7ec8feb3dd7ff9d5fd7cb5bb30576abe72b7faff366be1beaf95bcb9fd7bd63ef057cf4eec68fecf77774bb6f03e32af1ffb310f7b43cda6fe3eab31b5fbdf767ffafba78fcb4ad635fb967d2cddeabdda11bcced7bf5e16b4738e8cfff60d : Nat)

theorem tree_11_05_zero : tree_11_05.getBit 0 = true := by decide +kernel
theorem tree_11_05_cov : allCoverOdd tree_11_05 11 11069 5530 0 = true := by decide +kernel

def tree_11_06 : Residues := (0xbd7bf69ea9de3dd40dfbad7feddffbffdbfc773986e9d8e35efdf797da7fe76f595e76dd7bebfe76dfffb773d9fe567760fe77ff5b6a6f4fa7df7eb9fbfce08deab9eae9ffe409f7efbebca366fd0fd9390917f90cb36cfbb917f9f7f46dda529c6f9ef6afaf6c15df3f366273fcc66fff465587f3a129bbcef5fea55fe9f77d76dbc23bf11eb7de71d2debbbff85ddf6b6afff8878f56b57d3aee9dbe2fda67fd7afda7cff80dc7cdcd6f947cadcb03f4f73f7229ee7baebfde4663ff5beffcfdfc66fd8ebdfe6f6ab2fe56d6fefb3ddacafaaf536db7372f76bc4e9fe9d64ff15dfdec39349b2aab4c19bbfecf8e8ef506fdf3d4ac0f9f6b77c7457c6d63ed94b211b3fd71f53eeee2d5ac754fa7eff37f9fd79f2d7bf17ff7fb76a67762364bac7d862fbfb3ce0fc5cc47ffcaeefaecdaf73fbb3b9fe7adf65e466ffbf5becbdf9eefbcbd12df62965d83d141d4fbbf56fbd9caa4bcafbe1f8c9db26f8e66dfdbff79aaa7f225e3b7fe8f33ab97fba8c8df3e8fe2249ad371ae4ffdedd2ef7dd9dcdb7f5958d7e7f7f77babbef4d56ffffbdde7e3f6b0ea7f64beb6dfb733b7d218dcae786de8d8d7d7337ea1fffbbe4ab667d76dd99a49e9acb78e17aef5fd8fde57fc7a1ba63176ceb33ffef8bebddec9a3c69a7df7bf3bffb5aeefaaf36aff517973bb2f196f5dffdbe5fff32c2c55febec58c4a7974579e9ca3bddca9d7b69a3e9bf85670afea4dbbfe98f85af32a257cf53e519f52b7ea2effff97ff66c7fa50ffbe4ff18bd7573863b9c993beb92edf5e1a4e724e95a14daeca5fd37d6d48dceff2d6ecfdf3dcf5b30fd2f7a1cfaedb9deacac825f94795fefcbf398993b75b877e3e91677eeed15ac4fbc03f6c54eedd2d51fcfeff5fb1233c2c51eda6cccadb93e9ad7eec7df27b5738e76fe4beee7da0b8739bc8ecbb8f60b2fce567a1f19d7abfb14bbfbfd69bdf70b6b707f984c77f7fbfb8c867f83b5b43bef65aff7f74a37f57ae63e179a9cfd341bc774dc4f67387416f9ddf49fdb9c73ab793ef8ddfad65f276d4ccd96de28d0f31237ebfdfcfe2ad2eddca8dbf00f7c8d6a2dddfb9a25f1fb876bb7264673f4fdfea78a7e904d4d5ee76dd7ce17bd2fc336bcef3efcddad3fdcec4adafb2fe94dd6ca16a5c939c961ebedd275f7264e771873abaf463fc9f7fc297f8d9bffa7fffdd15fb52be629f2bcfa91533d687c65ff76c95fd439a87f65f165b7ae54eef714e5e7a8ba7948c68df5fea8d0d33ffe9f6ffeebda63d3773a7a2bfd5b3d57ddd6b7ff73f7bef9658f164deef5f47dfff335cdba31976178ffa9efc6febdd7a1c7b4d65e49666edbaf99b549f77ffe15fb33afac6c5ed879d4ec612fb733b7edb5f49bf95c35bf1f9eef7fffdaacbdf7577bbfbf9fac6a6bfb6cee6efbdd2edeffc9d63b2d64911fc5f3ec4c577fa75733c5ffb71e913f95567bff6fed99c7d936e4c7e1f7d4f4954e6f7dabf77cae0a2f06e9a51bed22f4f7dde7ef4df6bf7fd989e9bed79fe77377f3bd6cdd7ddd4fff88ce8fc1cf37f7d186f8d749b11bb995bb7fbffa3f7ad3e7afe7fb3fdf97cab8d6ad1dddf2be3aff362134a6df1ad8fa8b8fbb5be7c0d4af3efd82bdc5c7cdff7660cb555364b270defeea3fc9ae5fe5c8f5bbd3b3b6db2bd57d4d6ef37dfdada9fd355bd9fef5c6fd98fefcffdf6bff1989eff5d779de513bf3bcbf034ed4f8a7dacecf8ec07fcf96fd7aff996fd1f6e5dd72fab5abc7847ffd5b5beee87ff775ed2e39efb5e23f710f6dbafbbe5fea95febdcf7652173f86a98bffd98cff3919b3f3eea0dbd7d5bde7d8e5296ed8bfbe7fa2777cdb34c27fa242726fc2fd9b14f5f7dfbe409ffe5d5e755ec41cff7e75fbef97cbd95b6bffb9fc1bb9a9fe6f3bb7ffedb9ff5f7aedb9ea6bdb9ff96fa7befdeb1c6e5d8673b8ff6fff7feedffad77ec0aef1ee55e5bf7af5 : Nat)

theorem tree_11_06_zero : tree_11_06.getBit 0 = true := by decide +kernel
theorem tree_11_06_cov : allCoverOdd tree_11_06 11 11117 5554 0 = true := by decide +kernel

def tree_11_07 : Residues := (0x5bfd9cf3ebc7265ed61fe3b4b5eebe3bdbb1bdff8bcd6b6b7abfbbe8abf5f0a95c1f5f7dfc9fcc5e976ccedbdf0f73d599fd2675bff6b7fb5b7f961574ff6e7d359ff557dff7cfa9ff917eef99b95dbed797e7cd01f04cbf51d39e5d97dbda6f5a7ab7657e5b07c4cc3a993d6c55dce9e79fc41fcdafb912e3edd5fefd6feb9f2be5274dfccf587cedeac74f5b9ddd7790fff25f0f3afabf9eeffb8f96aefaf8fec4bebaf5ede9fbf7cdac3f609f8daad66793f9f637a1df7f27e17f9d75e86915bfdca1be4c7ed8a7d91bbda7abf9f36ff6acce4f5a233f8dcf56de1f5ec635d19fc467593a8f56fd89086bdf23677f6f9ed7eeff6febff2997cbc3443491f5dbf66feec6c5ea1dfcfcf6f9679f9a96763b3f89de6fe59552f79bb9fbe90febdf3076bd62f4f34099e7f7fddeeee1edb4bf2a0dbcdeff79ec7dee5ffbad89f3e8d44dc7cdce1631f4f33df757fcc6292e12db787b4afb43c74d40e257022fdfe2894339f23ebbfcdf38a73b9b993953cb2777ff5b6793f3f819fae99eccaeec79fdffe3aaf6ec796e9bfa2aaffc79f6aa5dd7ed73256fd5bfefa92f14829169ddfec921cf3f8ed4dd9366caefc7b3dd3dfcf9e77843dfafc33ff2eafa2107b59b365d7fad6ef2f3f2fedd09c7d9076eb79139ee32f0a7fb4f4fc37e935ff436ec573d66c1ecd995edbdfcb6fd3dd9fa7ef468bdbd36c5b047f7dca7d165fb3f8ceb5bbfbbfeaff33e92f7d57f2e32e153e8beafef7dfdb5f7bf6bbe64ff6c7c3bebffeda4e15e7d46fbca7b80cd9cbeedef3010bb1542f76fea488bcce8d0e56f587773d85e7fb973ff27b97d7da7ed3bcbc367f51fbbda6cedef37b5ca1d4ccf75ebdbfc85285d421c7709d694f72aa9ee7dd9da458b11e2955f798aa2775f717ddf7737dedead236fef4bed37ddb51ffef5bbaf28d7b2dbcb6f35fe9c4b7dbb5b94f61a7eefcfb7dde975d6ff6052d3868bfbdfd161cb4a06ff6bae97bbedf3f77e586f29daddbed2397facf6d3db4deb14f5ddaf7ff8adbbecb7d2f7f6c4b57b7beceefbbe8efaee45519efaa94788d1a25b9bbe779554ef296b90ee3842ba14a13fdbd7aef332b853adecf7b7365bddf8afe6c3d3dcb7e5bebe9de4ffce9dfe7a1bceee1af6a70b1733d11257f6ef42a8dd080cf7b77d39b301de53df62be7a8725b7ffd7dc3e36ff267dd6fdefadbfbef7f57d17ca874c74feabef497ccff57fddfddad731fcdfa68be53befe20da36cbdbd162f7e5f9bbcbf6d3fbdb7a99b378366bcea376c2ffac97ec3f2f2dfe50f4c779c89ed76e09be390bb7f4fcf4f76b5feba6cd9ade0845f574ffcc3f5fbc21ee79f3fbcbbcde3f75366c9bb2b71fcf384937fbb96894128f495f7fdabf6a4ceb7ebba556f9e3ff5545fd9769e376f55c7ffbf9e37753379975f981fcfc9e6daffeee4d3ca9c99d9dce51cfb3fdd7c4f9cc29147fbf440ea4702b2e3c2df52de1edb487494633feaefbccf2f8c6873b3e3b22b17cf91b5dffa77be379eff7b3db054fd2db787777bbfefe79902cf2f46bd6e0cfbd7f097df9dd9ef4aa9a7f67b91fcdc6e6959f9e69f6f3f3fb857a36377f66fdbaf892c22c3d3e994ffd7f6ff77eb79f6fee6c4fbd61091bf6af15c9ae623f98bac637af87b6af3b1fcc45af273356ff6cf9fd5e5bdd89be51b7e327d853bfda89617aeb9fe87e4fefb85ec6f9fc9e66b55b1f906fc35b3efdf97b7af5d7d237f1f5f7569f1dff779fd5f5cf0fa4fff09eebbb9daf2e357b73e1af33fb2e4a7d4f9d7f6bf7fabb7c7489df5b3f823f9e7973baa36bc995c3323e0da7ea6ed5e5af65bdbe9ba79cb8afd320f80b3e7e9eb7dba9d99f77e89ff95f3effbeaaff9acbe76ff2ea869fedadfed6ffdae64bf99abcef0fbdb7336e97a33f93fbefaf83a950fafd517ddfd5ed6d6b3d1ffbd8ddbdc7d77ad2dc7f86b7a64e3d7cf39bfdb : Nat)

theorem tree_11_07_zero : tree_11_07.getBit 0 = true := by decide +kernel
theorem tree_11_07_cov : allCoverOdd tree_11_07 11 11071 5531 0 = true := by decide +kernel

def tree_11_08 : Residues := (0x7ecdecf1f21afeffffbedf4cf73eeba0dd9d513eb21ef2bcecb81d7efc484d9d1b7cfda96e939d1d77187bcb346efbff32f6ffb1475e97f17b0fd5d13ff6bfc7b73f9eaf2884b12adc3fd7431a09d347714cfcf3c5737ae367d48e2ed7b9e30fb39af1bc3dff97b6ff6dba77f736ffd2dd14b2dcef9797fd3bff7b0ff6eb677a6af75ab161a6f64b2f04e841e3c3379ff3eee9de75cd5b79a975bee6dfd7feef077e89acc254bf3fffb32f36b7fddff8b8d2dcbaff2dbb6be34debe8fbbef85f77f45f4bc6577973663c6df8fdba3afb51eadfbc4bf77cbdb7f31b9fefd37185bbcf8bfbc49f7df1bfc7f7cf2adcc7fd77bcde9be8cc3bfdd9fbf76d3a0a5f96d74c894fee78bf293edadedfef6677df798b03bfbffe136fb1e4e32ffbf374ed7eb6bfdbddc6e343849c978be7fb335fdafa0b98ebe6d83e43d7beecf3fd3360edf97f1e6aef59f686daf2ebdbe7bfe6c5af91d67e7f23dfed84bffbbcd3e5f575eef35f5bb7ff7974af3e8f93be5b9de0fa6d6d6967faff3ce95ea5b6b1cbc5f05f4a02a9dbf5f773ed6b9c7d1e76df97e2cf7a0fb0f7b4bff6a26ffdedfdd9f3fd45db54d9d1793f7b2adbffffae561e6997f95e5c71fb137bd577c4eeedeb66b2fbf14fd40fe5ebf27abaadf15b68e73deda0dd6f5a57423b8b4d99d08db6e3e648cff817727466758bc756d459f9ed6543149b20f3e6cbdde37ebfb59bbb1f39aef2afc3bfdfece3bf5ff0ffa2fd6afdd28959dbfadb3c62679cf8d638dfebd9e0feefd3956965dfb86fffebfda75d0d13f363f81da78edbebd796a1de7d106f9cf5eeb67572b939dbd6ae7f27d8f7df5fb7cfa93ffaef69dfbfe777714b9f8b73ddb24eefd0cfb977767e6d6bfde6d6ab71f7a7bebefcaee9d7fef65767defff7789ffbfa1fd384f9ffcabd3776b4efa58fedbe7fdb9d23f626fd7afed937ffef8e0f6e64dcc3c2fbf37c0ecdcf3b3703ecfdf43c33b2676f071f7ffec9b7f5ebf646fc4b9dbfe7db7f1a5f72d6eecbd53ff9f21cbf85fdff91eefff7be6ea6f7feb97753f7d7de5ef8ed56b67bfd6b67e6eee9df30bf7724dbbced1f9d28eeee7fdfb96f75ffc95f3edfafbef1be4fe756bdb9c9d4eae6d77af39f608be7b8569ebd7db71e5b81fc6cfc8b0bae5bfd7fff61dfba696a9cbf77f079bd7fb1c6b1f39e6463cdb5fdb9a914bbf56bf45ff0ffafdc737fbfdc3f54f759cf8ddd9adfd7ec7bbd367cf04d928c2a6b79f9a2b6ae3d1ae662e4ee81ff31267c76db10b99b2d1dc42ea5af6bb05b7bce716da8fb55d5e4fd7a7f02bf28fdf4d66d7b77723eeabdec8df8e3a7a9fe996786a75ffffdb54defc9e8b9b2adba2bfcf9bbfb7bff6456ffd2def0df05ef347e9fb6e78be39d6b7ceefafdb954052fa0fa3d38d6da57a973cff5fe696b6b65f07b9da7dc9f17cf52e9effeddafacf77aeafa7cb3ddffd21b7fbc4fe7e6b89f5a367fde7dbd74f5b616f9af75678fe9fb706ccbfcf377debc27c1b67d719d05f5bfaccdfe7d1e93921c2c763bbdbfd6d7eb72ecfdff4c7278df6c87ffdfdc0d19efbee66f7fb7b5b7c94fd1e77f29132eb69fa505cb6efdf9bbfdc3317d97b3deebfe33b54f3efe3fd8fbef923dfd1f3dda18ecbf7f9d8cfedbd3eefd23dfb578adf5c5dbf1fb63c66ce9eea63d2fa2feefa1f7ddf17d7b2c7d6ddb4ff5d3b4b1d1ffbbfed6cf4cdfffcfd2a4335917ee0f77febfb677dae959edab3ae7b9777cff9ecc3c7821720f4d26f65868d5aef565ee6d76ff0deffdcbfe9e9f73b4d28bb4bff6cefee5db6ff6de9ffbc3d8f59cdf0c79deb74712be6c75ecea3cf3f328ee2cb9058c2ebfc3b548d2114f579fcede3fd6ffc8babf0de8fe97ae28dff6f4cffdf762cd3de18eeb8b9c97695bf3ed8b9b2123f7eb81d373d4f784d7c8ab9bb05d77cef32fb7dffff7f584f8f37b37f : Nat)

theorem tree_11_08_zero : tree_11_08.getBit 0 = true := by decide +kernel
theorem tree_11_08_cov : allCoverOdd tree_11_08 11 11003 5497 0 = true := by decide +kernel

def tree_11_09 : Residues := (0x59c1f1dfacfed9defeaeedd8bf6bd6a4bd943bce5fb7d2637a60f7d7d3699e90b6766e3dfaf7aa65ffd9abe47f5aecd9ad72f43d5d9eeaf64e9ce206fff80f5fc97cfd6e5c3ddfdb69dcbc9e7f6afe557fbd5ddb9bd3aebe93d7b14b2108fc74aff171cdfbee6ed458befd7b5e6deffbd3fcaead88bffbf9dfee7cf98ef9df8ec1514d1fd7fff1f4371ad4dfd6b7fd3fa87d9e59576ef95b7dfdffffff7bdcecfedd6a68e41fbf97c073cb6935fff7ed6bd2dae65a35d46fd47b5bc5dd1c7f78e798941ddb99e9e6e75fffbbb7f67da7fb7c8f775b124ebbeb9df998baafdafb7b85db749bdfbdb1b95ff3fd2c1bfad6fcee1ffb3fb56b6734525bb6ffe5dd3cecdafb3937fd7f2f1d73cc9c8b869debddf6ed5e9a3fc16f5b1fe455ddbcbcd21b487fdaedbbf6ee44eb0defdfc9d7fd7f7c6b8bb395d7f7679cfb8affc2ba73e5bf69f95af8f3fd3e3e4c6f7f6d3b9dbd63a65fe5dd5cc2efbb3d9f75f173bfb33722d0f4ddd6dd27dd347debf3bf727fbf9bb570f251e8dedf3bc597fdbd95359eefdba463abccb37e5373fbb753f116f53cef03f3f11ee9a973b99c32e3fade9d1f7eb5c44f1c1ff50b27ecfb77b6d62f8ff7c5fa36fdf89756b8ad6f52a34fc623edbfcb57c5dd4de52a7ffd7fad30febf8f1f80d58ad6a1fc7f47d2ed7edbff3fa9ffa1e60532c5a23e49ce3b7c7c8f7dfef0d10873eedb7d279c29fe6d75588b56fb275affd3ffaa18efa9e5382454dd579f75bdc55ddbae9fd6fdcfbca61d07a9beeac7a58f9e7755c7d7afd00c457d1afef55df826a6cf8b5dbd508dee6a04f8c5749f8decf5c1393d69be9df5df9f6bf818c27eee8dfaa74ec13f4b8efbd1ddddecbb70877c3ffef3b97f4dd37ddffa1cc75efce6ffafcfd77f2ff330a2acbcd1c3adfd85d5e369d8d89ba9d6bef0f717ef96f46199b436cb91efccdafff76cfc7e1fadefc6e7c8fede7ebf168d98619b168fd7e7b7f13e763f7b5f87e3f36efff5b33f789d36c2d99862f69f7e8ef0f7d6b95d91b1b96c7aba1bfb5c38b3d35450ccff4feebf3f5ff673f7ae3385ffbbecbb2fe9dcf7ffc3ee10edd37bbbb8bdf71d2fc8372e55fb1777e43181fd6f9fbafb97d96bc9c83af37b1f92ea31f205677b10abdbad1f365641fbaaf7f58bea2300bf5ebe3aaee79f1a5e3577d95e0b8653df3bf6bf975dbbaa3bdaef9eabb2a241ca795f71855ffcbff5ae4df6ad11aaeb67f9439e4bedb77ce108b0f7fbef13e3edc73927c45a34ca06785ff95fcffdb7eb74be2fe3f856b51ab01f8f1fd7f0cb5febffe54a7b2bba3ead3fdb7c463f2c54af6b51d6ae91fbf6c5fa3eff1f46b6deedf37e4d0aff838f223ad7ef8b97b5fc74c399dce9597788fcfc0f73caf688fcaeddfceca7ecd33d5c625dbf779aca9bdbfe9a3dcfb7b178a4f0eadd9fdfe4efdcfd7be2cbbe4bb6bbb2f0b44eccdfdce8faef9bcddf7433abba7fa65c6bdb9dcb6fef6327c7cbfcf1f5a9f96fda7ce5d43ff51df39e6efeba9cdd1d63efebfeb93fbf7b0d722776fddb75bfe12d84b3d3dbbaa27f8daf683fc597ab76fbbd7b961d13933ceb8f4febfec9cdf5b373cbba7ff6dda4a2ce6d6adfcdff8773f6b5fd834bfcffa9d8dbdfbd92edba1dedf5bf55d199fb9d7dd7248daeef13edfe5be6fedddfffae7679799dbb82919e71efe38bba3dade2bf62bac5a675b4bd6b7efffac96d3ce03e9fdf8271656bb7f373bdeffffffbfbeda9f76ea9a79be15fcbfed6bfb2b58ec2f8fffebf8b28a8371fb9f719f3e77fb9fdffd11b5753fcbdff7b67adebf7d1a2b7677dfb38e8ff52e3f1084d28debc97d75cbd9dbbabdfeaa7f56fe793d3b96dbfbbc3a76bf3e93faf01fff604739726f5779babc2f4eb59b375afe27d59bffa655ef5fbc766e6d097996cbebef065ec64bedfa73dc29bd256bd6fd1bb7757f7b9b7f35fb8f839b : Nat)

theorem tree_11_09_zero : tree_11_09.getBit 0 = true := by decide +kernel
theorem tree_11_09_cov : allCoverOdd tree_11_09 11 11059 5525 0 = true := by decide +kernel

def tree_11_10 : Residues := (0x2b5b595d53bedffbfc70452646f7f32e6fce72bdd8fd59dfa7e75fd53af3fccd90f69bbbfeac5ccd9bfaf6fe3fe374fff7ff4f6539f8c7cae6afff6e6636ff6a7dfeaff5cbf76bf6acfac5edafebdd4b6cdf31de8dd7fad6cf8f526d42be45a9f7d7c49ef33defe8575ff0dc9cef19f4e6ff17343bdc3b75fb36798ff59df89311ddeb3bfdefbbfa837571f439c6115df17a7027eddfaefbf5b5427e276fff7b635853a5e279ecbdbd98c737e6cdbfbd2ffd0a39e9de91bfae43f9db5596eb7d3a0fdc65bd3bcdfe7ebffb79c40efb3fbeb79bfb5782e4e5f7d6f96999b3974ca6393edfd15abab33a319dd76fdf3213bd9e47134fe6c3b7c96fe4ffdaccbb6eac5b3b77b0aef7ea3fd3f951d3e7edfd867d37cbdb77b3fb77b8e7fa3b49f7be2abefbe6745fb141cedfbf71f1ebae5efdcf96fa3a651bf2e5b739506f1ffedf84a9b84a5fb6ba8fd8c909d4e1f6ff413de7f59b8c845ffe9e6dd975aa7d40f5fcf1feeef7fef8eac7e9adefd23cf9ffa71edbab4e6fb1bfb3e9d99cdd8e3f72a0fb5f9de97995ef8851747ff7ea3bdb54d9eb39ed1e4cfeddb77276fbddf33edebbcd6ed17e1cb737778bd3d4f0f6fe627e99d655f7ea4bd35ef96f1526ef9857d5e71c45e73dfdd8e81d9c46dd25e96fe566396ff27a79bfdb1b3b29efc13cceaa1fafdaa8b1799bbdffc7f47c794bba62badbc6d392327dfd7edc5f768ed8d1b5ffbbff73fdd5f35e775e6fdf0977dffb41c678e3b7eab9eeffbfbb1e97cf7d5af72275676a73befcdfdfea7fe75dda2f5fd15d7e06b54ebf70d3ffaf6f3d94f2b4e83df9e5cf677da4a7ba6df6bdd98e7fb7dd3ba9058d769efbd6f61b7d6a9fb567f24f7f29002fefec7ffa77cee997def3179ccb74f1e5e7f775b4cf7fdecfa1bdd9dfdeefc88e5dd18bf37027970fbe42cf74f72f555f5eee34f399ba5efa6fe6fc377e778a30b5eaddfe9d92b7fed49b97fbb57ad0c51ee7eec3f67f65f7a5d99cf2c777afaaaf4ef2ef3427df0e9e40ecfd18bba7113f77bfb9bbd85f37bfef32daeefe7a78f2ed339e8cf7be99773ee5ffe37f7f40094fef24fe6adf956bed86f6bdf796eb1a095dcbbedfe719bbd6fb65de525bee6f3a79fbc172d4f29bcf6f5ffcb0efd72ad607eba8bfaf45bbae7fe57fbfb3f7dce56e6ae44ef5abef3e978ddfdff779d57edc71e6382dffbee90fbf67aee7acfabbfceffddffad8b1b716efa3b7ebfbe4c49cb63db5d465dd29e3e2fe3ffbdd99e8d155bf5f855733c83f794dcd8dbfd9e5e4ff69c66a7f697a4bb6239b8171bbfbce7a238e7abea19f764a8f69f7acbd257efaa6b997e467f6f0f2bcbd1eeeced387e8b76b3dd7b7ccfbbdf6e4eedbb7f3278b79cd79b2adbdc57effe2e8a11f7a99e97b9fadf054efc71bb399b97cdfd8df672d5db78e5ff9f3c4bf7b597e3571f7fef777f8f3faf02be55ae9bb6797ffa2131d9afe7bc82ff6f872b90931bf15d6dfa521d9521fb7ff8f60a9ceda74fd8a65c5f69f3bf7a75d78f8efdfb73828dfa2e67df7d547def92dc5fe71deedfcdeedbd3ecbe61bfb7e7cb8a9fcbfc57ef750deedcda3576dd335bff27f693edc367f2c8e279bdc84cfbf6ebb98c5ccd5d5a8bfb7c9c6532e9cd99969f6befa72741eadfd9ed7dfcdf70239edffd7e7fb3dcbda63bf05cbed769aadb9fc275fd897b979c50bff4bdfdb367ece319bdbd379e47a5ca1ac6defff6e47e42adafdf75fbb7e40e5e8fba88639c2f8eaec15fddf7bfdcd7bb88c91fb9aff19e6cdfaedc3bdc2ce8ff672f98f7393b0ffaea17f7bccf7923ebef95a27d42b64af1f36b5febb17b8cfb36d2bbd7f5b7a35f356fd6efd3aff57fbe56ff6c6676fff56753e31f9ca6f2ffefff2ec7fc7f6f5fd9b33a357fddd96f09b33fcf5cabfae7e5fb9abf1bbd4e73f674cfef6264a20e3fdffb7dcaba9adad5 : Nat)

theorem tree_11_10_zero : tree_11_10.getBit 0 = true := by decide +kernel
theorem tree_11_10_cov : allCoverOdd tree_11_10 11 11027 5509 0 = true := by decide +kernel

def tree_11_11 : Residues := (0x3db3bdf93dad17f32bf476f8f7553dfb5fdfdee6cbf7bed7b5596217cbf8d0f76b99cfe6748af6ef3b3ea7bfdeecffe93669fdc297d8a7bf7ae93e2f7efcffb7bfcf1fb9bdeba89be6fda70678b7654219ff9adb3667bf99fbdaf2a6f7d35ff7ef07bade9cd1f8eff5fbfec5cc235ce7ebffdbaebd995bbe1788bbc0f199dffcdd59be6f7b495b77cb4a907c8ff77b7a5be7827752ba773f9bf076fe8de65777bd5ff0dfffb43f0ed8b6bdcb955df1e71c73aee5f72beb7adadbbca97f5ac6925ffa6f3cd9e6d1471b69f5cfdfd8fe6f7ead398f7f1555d291bf493c159fbeaba1fab4bd6cbbe57d2e3bbe31f7b53e77efb9fb72ae244de73bde6c3d4d9f4ab965fef52b3bb7e61f51fcf52a1df76f14a13ff3f1ee4c9694e6df37d55e5276d4aee53e2d4d7af3f3ffd5fc6fabe61e9ecfafd7e5308acd336fe7efbab72fa9dcbbbc76fa7f9abeb65c7f19978bbfdd9f7d13746beadbdbc7adcfcd09b30b748e43e5f5dbab8fb21a766dfa3d6ac7b8caf7294fadbbcd9b4bdcebf136bf27bfffeed31bc086b9d7bbdd6ecd6ea6de73bffe2dac213b5f385d6d5bd3698b6b3d5f98df6cab702e35537c0e763adeb37c5dceb77bf0d7ef9caf58586d3e1dfc611db9346261efe67a77fbb377f7d9a3ae744bb6e6c0666bbffad7e5abd835defeecdf98edc0fc87fe3ff0a8f9bab09fe3bfb757a79e3fbfe87ecb9bfd09fb36c687ffefae2bdfcf99e58bff086dc357ae50fad57fde4cb24eda830763db0dfaffbddd3cbff9b6edffacede8e1fdefbf1cbff6cb9e1f76b6285eb7cd0ba83b36bf3da76ab767b6ad3e7b2f27f83eeff73736dd65754f7ed3bd4ddad3b55fbbf9f3dcbee3feaab7517a60cd258176a1c27847df767face597de70fde23a279f7783cf4bb764f7beef1c31bfbc6efb27f4dfd3fbeeec7e76fffb43efe2cad3b2dfdad8e31f06fa569bd778a3fdcbb5b77d9eaeb946ad23969c4b5629d7579beedadd3bfc51eebd96a5f60f8c71b5bfb4dcb5347f7c2dfff6e7e3777dfcbfb2fe4df763dfd8c38f77def26edd2f3c1eef9e45c47bf0e7be9a735fe6efbe21e43856e81a4b3065e8aed557fc77d3bcf9fddfaadcb5bb2bdcb7ef2aea6bb6ceceff77c1fe4f4de7cb56de6ed56e5bcfd6cdc15d0b3ed7a146d6ef879d36ffd38fdf7bf8717b735ffb76d9ffd3cbbbdff5fb0dbc6e0c15b724d327bfeab5f0a75eac3b610ffd1a799f3fbd475f7ffe1636cdf90bfd9d37e17fdfc79e5eaedfdc7f90d5d9f150ffc7fe13f03b719fb377f7bac1bd5a7eb5ffdd66603676dd22e75c59befeecddfee5e67f786462c9db8863fb87cb61a1af539f7eb0fdeed73ba3ecd7b5c6e703ecaac740ed536fb19fabcd6d196cbdab6ba1cfadc8435b47ffdce7b6576b376bbddeb9d6103d8cb77fffde4fd6c8fd73bd2d9b3ddb5f294ef531de356bc5fb66e584df1d5dbafa7c2712ed0cd90b3f3b5e3dbdb57d62ec8bef9bbfdd1e998fe3a6d7d59fe5f6e3ddd3b95f4ed5df7e7f6ccb3510ca7ebf5f3797867d5f63fabffcfcf5eb2b47ca7752b6e4a7aabecfb67296932778fcffc8528f6efb854af3f8af867eddcd4af7fa69d52f9b2bc367bdce7b224754edf9df7ee7cadef8c7ddc74bea7dd36bd2d5f85d57df9a83c92fd894baaa8fef19cb57ef67f1bfbf3af96d8e28b679b3cf65ffa49635afe953ddb5b5ed7d4efa775ce38e78fbaa9d3bd6d1b70fc2dfffb0ffabdeeea67b17f6e0fd9fcee5d4aee41e7da5edeeff13e0952d3eeda92def67d9abb3ffb998f03dd11e87dda99bd75dbffd7e73ac433a37fdfaff71f8b397b5de0f7effacbef654f5bdf99fde66cdb59ff9842a6ed1e60e5bf67d915d7bd9df8f3fdedff3f7ef47c975efde51be943bf966c97ff377bfde57cdcf76f512e67f399d6ef0b1fd3e8469aadeb7defd3677bfbfadfbcaaef1f6e2fd4cfe8b5bc9fbdcdbd : Nat)

theorem tree_11_11_zero : tree_11_11.getBit 0 = true := by decide +kernel
theorem tree_11_11_cov : allCoverOdd tree_11_11 11 11083 5537 0 = true := by decide +kernel

def tree_11_12 : Residues := (0x3b55563b7f9b7caf9b5a4616eddfefc36ffc7fe1f46a0dc147e1ff6cd397ef7ff3d2f8e8d29e5eb6e78e7d8fbd35ef5fce464ce5bbb9bfa25514f65e99f1a68be7d92d7ec9f8bddff7599d64f5fffea8f8bf7e625f2e79f7699977fbcedf54f7b6f32fc4b55c297fd74a37bfeeeed75f3e380f571ebd98a0f2df0764f74aeb5fb5c36eda9d71be0ee3d7cf3ad677637bfa841d968f0e50dbdfd449b6f8ca37bcf91c96a7f6b76edff1c1f2b76afe47e7ff1f67cd5756d5aadfcc4b64e9f473f517d71afbd6676dbff558e15771fd3a13ebd68ec5ee4f01d96f6bd4fcdf62e94e415c4cfd3d6b77cf73f1596aaa1e29af264e3dceff4bd5a3e20dafbe1e7f7eddfe9f3dbff5fd55b757c9bfd6f06456d7baec77effa31ff8f7c7bc19e7fa8adb2dd3ef5e23fda4acefe9edf5decfe8fc5bb641ff2dd4af830dadca1398afdf72ac2e8899b9f5695dffeee36e34f8ec98646ce25befa7df37ac7e2f6d7b9abecf6d1f7a4fd9059fbd1c0eb53f25fb3689f7beaffb2df14fc3bcc979bde8db0df56ec33edfbbc9dfde6ff0af6f1b78ffdffcb4b32f4f7aeacf5fab97a5d9fe23a7b62fd33dc61dd9d7789f8bfefe1d52bdba3ffee37aec96383f1969f4f3e7cb0595f5fefd0fbefe7fc1deb46f72f74af838e7df7feb946fe53ef5395f11d9f4fd0766fb76aae8e9ad972e5b8f1ef2df7dfa56e8aa92a2ae77749e2de3b361ffed30ffcf3f7bfafe1b7f8df94f1cf5f637f9cb135dfb7ebaa9776ab627ec337d4ede0baeb6fdc2e4f59c04ffbb6c3ef63aeddfe82f9df434bf3fa3f5cc701fbf2dff9bc76f5f1c7a9da7d18ac3e56df9bf7e9fd9fd4fcfedd3ebd6eb39aff9761eecf0fcd7f5fc15ffecdcd7dd75bf0bf7dc5bdf2f6fbc7fa4657f5cdc23ebfbfe935f92b8f6cd9fdecf8566912b673ec714d9bfe1f05de2ff9dfc9ed3f9b7259ff9bfad13d8b545bc65dde14b91f7edff77e6ccc3e658fee77f1a67c33367eeffb7ef89d287bba63da2ad1bc8b5fd9ff9a4ed9fcb793fb9ff47ba0f87fd9b28e37ce6d48966a1f37bf9b36f1d49fac97fdfd7c43b3afea625fe3df6f4fbda3befd0fdaebbeb3b37ffa83fafeb3f0f37786e9ff59cd76bd7cbb7f3f2bf9bf97efd9fb6a7c3518be5b95e38faf6e3d9ffb4fdf80e33afc5fcfd2c2fb9f417fbb75c6f7c36ddff2039af2743bf6d75d07b72becc37e46d56ee955d7edfbac8d39fec6faf38f29fb1fed87f5fdefcf3ff0cb7ff86cdc7b4792eee75454955176a5fbefb4f78f1da74e9b59717556edf66e0bf2f9b88fa9caf7ca7f629d7fefbe71c1f52ef4ef62d7b83fe7f7df0bf7fafa9a0d3e7cf2f9698fc1c69375ec77ffc5dbd4ab87f7fd1f91eeb9bb863bccbf46de5c47f9ba5e9d5faf3575ef2f4cd2d3ffbff1ed8f6f50ff67bfb93ddfb7cc376afb0db17bd9e933dc3f28fb4dff57def916cdfa4fcad7038bdf9a09bf25ef8b6f37d59deb6f47e35ecfbe5f7da47362619371f2c76c777ffba96af9d991174354efbf519c853b5b0c1f52bb4ff826dda3f17f37bafb797f73525bfc47af7cbb4db515fe7983de3ef1ff8c5ff7ee375deb6a260f6bfd93eaedaabfaffdbcf97fbb7efe787df5b047c5abd2ff73bc7264f5947855569a8fcef3eed6bcbf323a82729746fb3f2bd6f69b80f277a3716bd7c85cbf8eea871aaffdb6e66bdf58ebe8afce2f9726d233fb55ab6aeab3e6f8ffe7e27f56ed4f838ffb76ed6fe569389f3dec531f6d922bfbdb0a70f169b8215fdec6ee6b5cf3ebc7707d8eb95b76c3adfad752ef26e0fb4f0519bd78eaf01c7cfaeb7777fdec52ebfe943aad23f4cf6def2afb73dfee9996ef9e74fa467efd1f157fffaf26b99aeffbbd1f937eb49be7d1658f997a6f28aa45fd9ddda7326273faf7acbdf1be71e76d7a794b171f4bcffef7e9cb36ff87e283b0562f87fe3ff6c3f7fbb768625ad9f53ed9fedc6aaadd : Nat)

theorem tree_11_12_zero : tree_11_12.getBit 0 = true := by decide +kernel
theorem tree_11_12_cov : allCoverOdd tree_11_12 11 11119 5555 0 = true := by decide +kernel

def tree_11_13 : Residues := (0x5b392ca556699fdf3d1fbcc8fec7fbb71df67fcbf69f1bd7361e3fff5723f7ee2da45dfbfff5fbaed7ad334eb77bf71ab67f6e4d59c2ffe90bbab5e1f21dbf74cb97970f5ef4742fb5aff1fc1bf6e1fbeedf7eba77f64f461af9df7f2a9aafb7797ef5e7fdd9aeaad7d374fcf3fb3d8b4cbf3da1a2dbaa2cf575f77f8de4fababd41f78f38fdf09ebdfac6d611961c1d5fd752fcfcfffaee6f3c17a7faf3fdadfdc87d99367855b4b7df7deb8fb7b5f7d31ffcbe9f7b7ba727f73fd08eee13ba1f18db78f65feff4fd6d537bdcbaedf66eb3ef477f2fd6d58cdcbb3fbd857ed5ff595c0ffceb3febcae3746f72d271fddf8e50ffbfab5f4ffe7e9cfeedddd44ef2d5dcafcbb462d5397b7d38bef08c53b53c5779d215ee6dfee6fffb8eaffb16dd6d3e163dfaa3bbff17c3f83de2e8b611f8fdb0fa73fbe98edb99ec7df5f37cdb5e53f35deb9f31fea0da71f8ffcd7db77db5ffd7a03dbd96bcd1e67f9b0e5fa28cb59048f8afad1a9ba97de9ff13bd6769956f897c6844deafe0debde35b7ca4e5b7d7328f9de50d141fb553de2c4b5cad35b5b7d9a27ffecf7efff6dc1429b51f7636906928ba93def90dc3119dbfdf57f8ebfbbffc73e50bf996cbcc3798a3e0c827375e7fdfe8e7fcf9ffbffbcbdd7f63b7f8fb2e773791f96f4a67b87f9fc3a13de13ac680e68fc92c17ae98763fa03b6b3abee3343aba07c1d1fe3f5a7d7b789d667df36b933edad3f1729ff7fd776ff356fbb7b4b831150c1c79dd6634bb8bd8eb1fffd7f0dcf15fb5f6b28df1e7ed5cb75d9b8fc87b3cd67f1f5cae1f9bfa7f75ffe6c7d96573fe6ef6b76ecd9cacefa55cb77f1ff642a47fbed0b05bae7ab55cc3135340bf6fcf3bf4b9db3a1ed9ed4d47aea5d27773770457f3d5e479c91133e0dd4df9feec5f3ef7dfcfedd77dffbf3bf93f23386e075c476becdbbedf7fe5ba878abd9bc96f9f376fbec2d7db7b292f0debf32c19ab340c16bffbdffd68302cd59834cfd7b0f494dedbeb437df6ecf9f693d9bd51e15da7fefb7ddb37d6e23ae0761cc4fc9fdcfdffbeebb7f3fbef7cfa377f9fb2bb07cc88939e27abcfea20eeceee4ba575e2b2b79b785cdb9d2fdcf3f6fd02cac8c33aad5e75da0d0b7dfe25426ff8feed3aa5f73539b376ed6f767fcea69be367ffaefe5fd9f8753af8fe6b3cde13f1d9baed3ab7e78fb14d6fadfa8f3b0febfff8d71bd1dd2c66bb9e3830a88c1d2deddf6acff6eebfeff94e8fcb5b7cc9d6cfbe66b91edebe5afc7f8b83e05d5c2cc77d5cd6dc05fc6e1975e83493f16701635c87bc85c3f9fe1de652f69f89ecee74df1fedc6febbd3dffdff9f3fe717fbfe7aece41307c519ec33d3699fd0a7ce3ffddfd71feafbfdb988c3b09f7bc95d1496096c6ef8ad94283b6fff7ef37ffe459bedadacb53ad2347bcaadf828b0a7b9f14cebeda7253edac7bd7b07f57b22163e91f6a996e6bdc8ff97be95d958b5f51f1209ad3145fa70d9fe678b3d69bdbc05ebffadbeedbeb3ff1f8e5b057f8cf9d7bacfca7adb3ecfafbe3799db7197dfce5f0dbf1f886d1747bc1fc3e8ffddc55fbc687cb6bb68dff571dfff677fb677a84b9eea3cadca310f7d1cbede9cab462dd3f53bab4f722bbbb77f397e7ff2fad5fdff0a71fbbf8e4b4ef62ec753d7fcd73ff03a9affab7ea1bdfcdd3b31ab6bf4fee2f7cd766fb75d3bdecab6bf2ff7fa6f1edb18f85dc877710bfcefe4e5dedef97d3ff8cbefadedf1d7befbed2daa1e6c99be13bfb5bfcf5fe5e83cf6775fff3f3f4aebfab83869886b635fbd790fbf1cf1ef82bd5d5f27b1feefaeaf3455db4585bcfd32d1bcdfcf3f2ecbeb55759bbfe7af7e9eedf55954fefb9f5862f26fee5d7efb77df876fd83f8ff5adf42e2f7af0e9e9d32efdb84f87ad5dd097ff439ab276fe6d58efdeed72ccb5eb75dfafffdfba25b477efc4eafffc786cebd8f96fd3fe6fb8eddfe37f133df8bcfbf9966aa5349cdb : Nat)

theorem tree_11_13_zero : tree_11_13.getBit 0 = true := by decide +kernel
theorem tree_11_13_cov : allCoverOdd tree_11_13 11 11279 5635 0 = true := by decide +kernel

def tree_11_14 : Residues := (0x1fbe1df1d0fd47fa1c8efffd969417a2bfdfbb92abdfe59ad7cdec9fb8613934e95c727e4374f6f6fb35d6a9ef84779fff6e5bf7fff3321b50baa7d833dfde399dcbf2ffbbc3a7af7bebc23fffde97b93b93e22fef7cbde5f7efdaeff35dd2f7da35badbf493fff6707b73fce7b3c9c7453afb379a7f78e7907eecfeef1dffd88bd6fad716757314567feacbc6c462bf9fca3abdc361b06917ea67b5bffde7a4dffcf53dde43d06b6aeeb7a04935ecf99fda6a7dedab8f6f61c7fbbda7d4afd3baa3def6d240376afff1a59bc7ff5bccfa56feae6cc3f638f0affeae77f26abd9bfff4badaee6334deb9effc3d3beaf7b34483256ffb3eb27ae9ef291ff7f7ebe37f773533f8ad55760e3feedfeea1c9bc7ff779ea791444fdacb7246ee69ba3decefd6fffb35f2a6fe74cd7dd0739d1d517e9f6c9a76494156d53b895de6f3ebaef57a38f8dce6f1db6fee134efb7c97df5bff4eeadcfa3a85a96cf3e656793bfdb97db2d6aeb8ff57fef27ffa3f5773d3b110679cdf2395ef10655f17b7e7be9f6eb9ab89e58c77a0c86fcefcaaee351d60d73f87159deda20916fa4dbf6e96c9fe6fd6bcb7aefc1ebdaebaee231d7cfbb4e2bf69cbf7ea0e7382a3ec1dde17ac2b2b3e39b7faadeba7fca68dfd339a334c3f927e72f9ed3da13fab91ef17687039983fbed1f94dbffeed7a3b88e74eb5f7691f51d9d6740bff175573d77cf56e5af0f72d6bbfaa6d98d0dcfb1e632ff23ceb9d414ff2fa99fbed5873bbe96d8d6edef7c9cf9e4beedbb6767aefbbc67f6db8ff8aff8a6ed978fdebda33860eed8e784457c3f5ffdbf59ec77df7a88cfea2e2bd7a6ebf7f0f49cbc37fdfddf2bcf0ea4f6090eecc9dfe6f8728d70e38d6e5d7dfdfaf79febb2453ae8fffc9777ce7f76f065b9a1bc2cab78b6e2c7ff5d86f4b2bb983b2f2748f94dd34fbfc58dcc95b36bf75b7f471bd1be57bde3957b7aa1bfc7feffe7dc0dff209f3fd67fea5fd23cf12fe95ff9aff3e413fec0ef9ffdff8ff6157b7aa71ef7a9f62f638bfb6bbf5b36a4cec68ff7cb2eca7c4b93d370677534bd86ebff8d1db47b54d0f61676983dbbf9cfbba4fffc5d7289375fe7bd7efefae9dac71c3ac5387d9fee4cddc241bc95c3cf53eefeffb0f4e4bc3fbf5d97af51d15fcc457befb8de6bf6ffebf0fa88879c6ddc187316f5efc7a6dd947fd47fc76dbf98f77dd79b9b76ddf49e7ce4fbdeddac6da5f77386adf7e657d3fca0ae75cf13fd319e37cec2c66d957f75ad3bc3d69dabcfbaf3aaba3ff40b9ae6e2be25bbeb5cb9c47717addfff6ca7e2df7f06670385ba3de2757f216f2de7d39f927f0cb316732fec594ff975ed57fb671f35350d7a1eee0df150739c15fbf4e5bf51cb77cfae311dd75d6f5e0fdd7b4f5afd9fe4da5dbf6c97da24116dee6a387f3ac1ae2b1dd54fdcfd84c17b8c69e475675dbe5f79fb7a3ea9823dea713ece79822372f3babf17ff93dffabfc75d5ad36fa76ff7279a99f3cda5685717ced5dcbff6befa4fb7dcb21dfdb6e3d9cec7c717abdd75f3d9eea4772adaa0a49b964dbe5fa2ae2e7382efaccb9fd953eb37ffdafdcdef17659dd893b4d6fc88a2795e7bbff8f64e15dfeddff1c1baaad47f32b3bbfb1f5fbfbfe253de5d7935f37fda93048b37bd5f72f0ffde75ecb319dd6d74bfff66f5593fb9d5ffd43c71bf0cd9d5fda97ccf6bff8f66963ffd5bb0092dbdef15772fd4af96f77f8e1bdbc756def9596fe67cdeb24817b5dd5b582f09eef2bcffec979efff6b7995fa258361b0ef5714fe7f5188d8f4d5ff9a8a33ab9a3ad7daf446ffee3ddfcddf8279c7bf967b37d728b8e4f379cff3b7839bfff24bf6d76b16fbd2eeb3fdd6fdfbe9ef4fbdfd11f277277a5effff10f5f7bd7970f77fd3f4ee671efef306f95742b61333fffbf69dbffe7b887de55aeb37dbdbcbb09f938ea5cb2721877e4decfad669fef552777eff517a0a5a6fffdc4e17f8afc2e3ee1f7f : Nat)

theorem tree_11_14_zero : tree_11_14.getBit 0 = true := by decide +kernel
theorem tree_11_14_cov : allCoverOdd tree_11_14 11 11321 5656 0 = true := by decide +kernel

def tree_11_15 : Residues := (0x3dceb8dbd94fc61fd16fb61dfd38fddbe3fef3d479dafee6c3f3afe579c0acaf3f1c1f1b98df7bfad0786dde75cb75c7e2d60bcc823be367bbf9fc4f5ff4f7c9fbb073e6e17fe5dffebe3132e9de173ca7355d4bf2f2ecddbbe5fedcdab03f67dab7ccdfeda976cfe41eeee513bc51ca4ee7c7abccaf06fc189e8aa77bfccfbdbdc16731f3d7ef8b04fef794c7f183eff358f705bf3d73bf7b37f26fa365e8bfd6b0bc36be79ee23f7f8d79931dd7f9eaf785bd09be143f5de65e7dd38fdfd9e68fbfdfcfb9bbd477ece8f69d6ddb9acd3fe7fcdefe35ef57ced9629552fd39913dfd3fb64afef9bc6ef6f5f377f178f9ef73e1dbbb6d97a6a6a9ffe73ffb9ee38f989f7f7effb9fb1dfbe97bf10ea82bffbebbf1fdd96fb6f3adaefb4abeb7edebfdae4dd5df67455bf5ddd06d39c549dd4aff2ce1a4fb526f53c9ce2fe749519ef8e9cd5bfa5e0eab75fe2be91d463fba2f9375492e9b74fff6bffcb6eb59fa3eb437777c8dc6fbf34d7a08ba11d2c75bc8264cffccfbc5def7c67ad7d9f3fed304cb6af74733c7375c767a62b376fcf037dcebffb16f6edfaf372a43d12eee7bd47b51f7af7c5fff81d0a79ba379d9a2589f36cebd3de3fc83be0f5e7df6fc15cedeee7decfee9ebd12ffc6cec7bbd552df3899935c9c3f72f7faafb5ebcff51edf616ab2dfcf23bbf26ee95e3774d7be5dbcd5f475f76cd6e71d3ea9a1ff3ff763e2f11af651ff3a5befe9c6cdb3a2e7bbb3fe2cdfe6196e5b1f7bdc9de09816fab384172dbffbfeaf6bcd7ff923fddc76f5e5f8ef37ff74f795ff27c36bf7d6d6fa3c3465b7dd4c1745d3f1d5607e3b211aedc3a8bf1fc2d99aed10f69d896cf84f7e7faf01dfaa7c11fdf7f3fb5ef9f3b45fb8bdbe07a74ca78fefdffef9d29d9f4ff6cc774ee9abbf27f4cefe891af7ff83fd875f55ea432def533aa891cfc89f99ace6f9f5e6faf27555a588ffd08af9e8e0e7fe46b0de5db9b4a52d9dba7b0d627fe707179f510bff11a5aaae4f5f67af9f673599f913f389155ccaf7b4c257aafae1bfc1ffef58917f732fe4fdd59772ee336ff2f9b94b9f7ffbf7f1e532e5e07dbd1dfa2dcf9f7adfcfefbf883e55fb80f5fe7ef21f3691b96f08b7599b43f8fd15c3b75884dc7e06ab8fcba2e832bbeda62c3c5f6b6befd6c3e4ffa9ef2effecf71fa7af6e3bbfc49ffeb3d6f57fdffdb4e821cd5f681907b93bdef8da769867fb347fcddde745cdb36397f7da5cff8a6f588f47c6effcff85957cb8e76b36efae2fab3dba7deb2eec7a97764fddc4f3fb4d5686fb78aff3d7adf55fef4efc393ac9991cfb4aabdde37363ff48bd7977f37be777b73a83f6fbe7af07dc13fc7bcbd736cf91a459b9ec5d9e50b81fffa3ef5ef8ade2bde77748bc254ecf5fb76f68dffd73bec0f3f6ecd465e6e3aece3cce2ef56d320cb7fcf9beb5e63ef7ba3df33ff326413dae34b885d105eb2cfdf63b13eeeec2d7c5f9ad76d3ffd6fff2ed97492aec9f45dfc62b897d47faed5707a5fdab3971f798a92e7f47393caf64adf258734ff52bb92a39cb60bbbafdaa2e6fbabb275bfd7b7ed7d52df75b5cf6df69bbf8fdd7dffd415708fde97dfb8df9dff7efef919f1c779dffce7ff956565e9b6dddb87cef79f1e8feecfaf6f763d9f7f526dfcbfbc899cbf4aa9469b73eaf7ac7f7b3fe7fcb359dbb6b96f1737ee2bdd9df3fbfdf1679bfbf1cbbe7a67bafc287d90bda1ef579febb8c99eb1fefc4779e7d6c3d0d6bfd17a6c5f64fecdefdcebcfda0ef1acff7c18fe329ef7f20d1f7ebcf8ce683bdbdf33fdee55179183f60f533d5e3e772538a3dc8a7777827f36e95b7fb33ed5be6fc0d5b3b7fa7ddbb374f4fd2baace53ce87b974c8c7d7ffba7fe8767ce0ddf93ef2ffaf23f9fdde6c7dc4133d06b47e3aed3ae7bb61e0b5fdefb19d8f838fcf535039ea7f5cfc3677f5b9e2bcf7fc7dbbf1cbfb86df68bf863f29bdb1d73bd : Nat)

theorem tree_11_15_zero : tree_11_15.getBit 0 = true := by decide +kernel
theorem tree_11_15_cov : allCoverOdd tree_11_15 11 11239 5615 0 = true := by decide +kernel

def checks_11 : List (ℕ × Residues) :=
  [(11057, tree_11_00), (11047, tree_11_01), (11093, tree_11_02), (11087, tree_11_03), (11113, tree_11_04), (11069, tree_11_05), (11117, tree_11_06), (11071, tree_11_07), (11003, tree_11_08), (11059, tree_11_09), (11027, tree_11_10), (11083, tree_11_11), (11119, tree_11_12), (11279, tree_11_13), (11321, tree_11_14), (11239, tree_11_15)]

theorem pass_11_ok : filterTreePassMulti 53969618690007324167120532214224283903210802107606616981994734573 checks_11 10999 2 1 [] = [11, 12] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

def tree_14_00 : Residues := (0x1c611005a00d852855594a2ee224d200a221b4c849f428d6a75364894430bfd4149a2d275aa504a0a02050a14028904e848c31bcc1b203de1c1920b054530580b0f11d44fb5558d53103ce416240432ec62f4639886c99688f4a01d8600f0cb401039d80c908440ca8098a028303282a0ae3545008164c3e060501134487012c6a0278f225b024226dce0cd58b0e1240381614c13fb56341a8106edc890080d43ec63a84a2e0114c89af38810022135148460052848192c0d1163a594c3e092c30d0f3242c259c11cb803f2509ae185990e8c0b27e8000446bef27336e40283179bb57d8e44282cef58bb00a5764080a2c918f5023e0107405ce844608bc5a70469af818237c40401a473c6613c00c5230a9050380688a06a280801497368dc9c94ca02c1c8659332b180418c792094cecc45bb001c90b701027268f1dae02611c224166996453d409810b2580a4a5dc01ae220483ee028aa017f9e2ec3148f463a901394632545d4b51ad8a16942252d9438181b84977809a86340f3e8019b6e903021b1b017c620837aab1347e1d22d6b3260490c00090bb8bec804dcd050ebb29c530cc058bb40e0a4343e30a650500e18829d110c69395501a890c241a9cc2d4e8a8e3a8502ac05c0e9976a186841d49592d205cc004c8e925c440e8a731d910dd010942223971a5011c308cd0ac481062c59b599362a796415031f38a0146ac9ce914e084b4a082ac03ed7a2744c694d46a60c0441323e88c3a0012ed1ce6a06bde62ad109549a0b3eccba60045358d0505620236635497250dea44812fac238f51624405d183355ba0b43f3a182a71a0413843e95c4bbb104402980ac049aa83ec990d0862b78c2a1925a78248cb4b5260f49704e3b11a0025e3444e8f26ac44120889238135b184444915a408c0fceda824ef036bf6ea90119005624a570c030011d73c602503153454338712aff318f9801324449828d2414222d83e1a011a24304691d82005508599c5db9104a536b196c91c699904b0220382a2f2a1209bad21847392a600410980889060e173821680a529850000df9014a65b0621402ae4afb028911faa21793bd9fe397307b1623004610c6f4080230460421b040180b1730444825490c801a4d31a5380a30d24a0c88c39869908130113cd7c08832c98aca64b0e20308424c0c3c420de18b4945cdb241822680add16fb06bdab521c20002c0280a886963f16cef80d8286c81e17188940508528600a1002801c8714c6a9206953d249a19c14b9087db8100c619c94380603791a6b2206d2ae905814b9abe2d9816614338c8d92454b69e5e38752fa410d7550f0ac80cf4ba025eac041bc594c0c001430649cc025101811f6016e0848004458a9c4f00a02c2699440de127a8a399a0d83119059aecf18b41e85c156084ef5080964f2c2a0a0cf61bd2f40f7366a2026d1233844e6ea9bb112200d0162099eb9c6197640f55c7c005901c97a9003322f096a6e7131883a5801819985020fe480f6598fcff168bc2c067acf4900c618191a01280e7110a2c04616f88424e47be63154e0cf249d5b241450a8680c46975fc47cce350a9f696d6354a297207d1086d330319c840e113121824f610003918ac4c38308fa34679c022110ec123a2f73d0811481b517821042ad089a0478795c8d063e4a9b64ce6a55744557098e98216ad079a22e218a0b08e42cc04055eb2060b34b854192046ca39a04a226a065ab007dc99260654261811aae20a06799296c405113ce14608307edce02ad3da0995b58312546008c42e903c08064f4be86ca44bdd65064412440003f330d468bc46821d1b285f841a2d172c7143a12a11059ca4798968ca290cdaf521c096b482282c52aa2616b6450007a7d30f76501c000d52034204501cad45010025b9e596806d6d2a59782601c5128101654b : Nat)

theorem tree_14_00_zero : tree_14_00.getBit 0 = true := by decide +kernel
theorem tree_14_00_cov : allCoverEven tree_14_00 14 11069 5528 0 = true := by decide +kernel

def tree_14_01 : Residues := (0x9381149cdf536389488611f198066c251db21dc1859475011be3269e691b18fa936932c109429727072cc7f91713c3d1216652120a014044d0e0157b314d46bcd1e0c0404f902036b1a60553475b4d14a290d4159d09289094182f0405223c0097c08ca5ea64fc00021114dd253442342616b70e30e02b0c008002164611508140a4f211012561e41e51622afe4e9d83980320a6e81881294a0f503a726eca4d4142b788b8582051080e80c490c0110088938346966f32c923118471931618204a6a39f011dce925a0763803af5c80ab7a1638b0b660c5122087c441a671cc8156e620049fb520ac754104897141bb655153f556c4197692bdbd2a15a092104458056244cd4888c10b251422a4143f608288011134f1b30113663420642b0d50152426700e42307478439e230c8123a114cc119ea49bab77c2a1aa7114b2941f890a6512244be4c4de25770ce0234e70228810780c1e2908a8bc6770970c683b49048da8495a866ca8c9025a010d1111f53400f905219f4761503991d267a9b08d148b52c01308a340022d49140472a8ab3b8e286a71cc9a26d34011f1232851c89b824282e82001e0e7428c5222cb88a440880194f4c9107e45e402b0379db4202404231364e60d6725352a13b670122f913c24f562415a25330a29a03d08438a762546839c681de0537398c1264e100e1028f23c008dbccee990cb898c4e12a1f2a1853cef19c2d581100515407918c37412a9624d02a031085ce29384a45b236a00680892b2046d38e30d750781c2140bee0fe5685722ee54d4510d20604c114e062aa8810844e3124435944cf01b0cbba0a43e28496805920a4682e41cd1b6c4418e10213528106082380f3f09322d270cdd621a06ca12056e72f5af24622110d5415208451010166201eacdca3981a990eb404cc325a201296837dc65a06100646101a331de90c28045e0d03c13920037061c1996909b197a1005f4b8bc801e44061cb48050990a49c828218473408d04094521a1e615bc431ad7cb44fe0d5f080c616a9d5018b0d704849f82f4558079c1c60a384284401937c002001b61730a2016d8402892300d27f0576c6090950882a3334405e130142c085ccc0adac536598fd6899040d914b1a93c3101407ef4211843504ae00b5425ed10663a710b6dc11ce0548f859824540b50141a0b80e530208b61205306c5f44d021c0a8810a2a92c108c816eab89070e0241160f72e307a6222ab7832e4826640f52a819cca00383942b03356080e41a580432cde06c2140b01140ecb194ad70c7801a5f0fc60d30ba10618c10c1c028ac6b191c915a9c5204191c6e52e21cd55140221215874633638a41152055380c8b7a621dd808054d83866c878dd0043e5dfedc1a1a70491f9401c21563906854d32863d3041d710d5608caa2655cc0b08972210240e84888856e4745099ff085b542382ac0afa283984122155d0d24888224a6b05870810ef333278300e065ba1ba0a895fa8d84cac74e03f8009e7682521c32136710051442861e10e19a60cc28001c10849f900e207a50942b6d1800a78bbb252aad49434b240420eb81020c016444683fa9b65d842514c4ae5244c0a0771b338c82bb810ba45300870310c4645802e52807c10e04e12ca515460641930deb7c1393c463500083250fd3f8184eb3c964182e041029a182745dc2a01008033450a80e02617a841a0233f708b531b0dab9534310da09809a4330251eb05920df8a410da445a84087534c2f006820101461c113d09e6225019299e584001100c6520a6d664ec8068b48100c288c6a05b28b270c03a2d1401188bc780a3c631490eecc4c5c78a0404d61554031935084d138a48099ce4d0480c880108c08528e44e5248f1870f0eb1a6d144081862c23084e5439ecc60852168118d9405720e420c2c8ad5206c8094ce0a3 : Nat)

theorem tree_14_01_zero : tree_14_01.getBit 0 = true := by decide +kernel
theorem tree_14_01_cov : allCoverEven tree_14_01 14 11093 5540 0 = true := by decide +kernel

def tree_14_02 : Residues := (0x4521c1123070511076ed4684821143c187bc80a94cce06afc5e0d221e4c2009e99bec601a3df1f11778a15266164a42f01dc06c21da900508b821864602815a884019982592148be69c4f9583d5029e2d44c818d9248c7599b24f2aa564bdd426179868b711ed94fb146a0b8fd4c9410c04218c90384137946ef15491428b43032252ad08f89d04e10948e4870863820068b88f0255110037c0050a7f9f135bebb22cb2728add09205026b8523aa635fa1be6d0724684d88189e4065c111b47786039ca68d69ca00a1e0e7e10b120308aa8a0935230ede250109a40f374119f22e4f44b1c0515b19983fa21022320404ab014092081b04663000821943fe971aac01c10732c999245a09036d1b074953d382f3c106123920f1fcd4af3070781834560341828d221b124000188dcf234b88753947d20202098e79282140162b1cdc359df2463c00340a052b402dab8e51fdc00020447740132151268b7591465041fa7412154a404684a0831322cb485cbc8e6dd2eb4904613c068dce370db068adda61921c095c94d01b96680622f2007ae14012217f2fc69ac462cc03b72896a260d5cb27ca0030f20054578439390dd015d60f693d005a8ea9b0182006fd119c6c5ca046223fb229404cc82b815620e531201783e3029108b63e2b644c087a5428b4b1265409a46108c1147ab02c402a2ac44546ca4a584ca4ceed9db63c24a8122a6572eb1db7812cd04c91e515bccb251380e865559b14403ca611920dc20c4bd52c1aa0d2a3387440d019007544125401a1f8ea091340b0918102950125570008932e55412cd41f217fc7c8a481293863808540f409d1c736415824152469eca4140100806ea3a1880c3e4e2448e619fd591c139a4c3214a5404654c16168f5068dd89d814002050c136173c62301338b2e00f0555c4010e0542018520a291673436ae4a107609938190b8a88693306c31a5024030680a06a2808f3a181da691a009957099c3728ec7576efd6451cf4631394c4dd00046d1304a40537070406959b8cc00d394db93760088247f19707e4840ad68cbf01978010a40221fa470a068f453808412e270199f2645b0a09ca5e76a333650e66ec962a059891610a32783524074209389340a19d4295a80f882036340614a050fb0c2b32241050000571934d19208a45f6502ace7c51f98c03220021004f104c009f001e8c63002e0642466a5135f0a872840a339a73481771193238f0d080200748e0e0b80d694218234047a92003f1e20a0400f1493929211c634892afe6f9fac00053587ac3612621021a14d22ad2c84d085830166290344006b0621e066850a109a43e7020020229ad000311ae81884695488b630dc172909a848c30882610262ee226ed0a181070da4f940634ca51010804b440d0180c098222e111218d1035039038a190b0442862020013eda2c032c35811b608ab6917e28139400dec638c65a5315b14ab0d226804b0638d470a05c20045430b19713668a4228d0c9421c8d80230a4c20bec701db27149382718208391c41ccac88017824d88e91a0a41f80418ce708a9b6403c072c0e844cb69be96ca848660a14cce0a17802000d2a0123046502758348c4858d5224aff8b3701175434081df5f6204342843a2fe5a9918c692037644dc89d7a6b13a0227c2ee212043bda84017f2a4fc40f7126730568540db8282809c38cab4cc214fccb01037af0d4bc54d7d7c4244dd66311cec0cc5bb862e000cd3ac9aa8a8bc8d6c9b9420822c7f0572e12020913238c257684eb97c5e88004ec7050d0c5685183191401ed79f1374344ca1c1417d0696091e08f0100422cccf58486043dba389821b117f6f93220c932c764375130e02e426045754269d6888149cabc427ecac02418a0b458455645b8c8e9e4ace41128d4c59100225ec86091ac50295a0cf991 : Nat)

theorem tree_14_02_zero : tree_14_02.getBit 0 = true := by decide +kernel
theorem tree_14_02_cov : allCoverEven tree_14_02 14 11071 5529 0 = true := by decide +kernel

def tree_14_03 : Residues := (0x419a606baec0820c4613188cd5d2400140820c1e2948ce308086d603e138e818ec92036025d949626856884d13308f58115520b0a08d1a4e019b6cd58410d0623d40a05a1c61ca1a8979e818092852e99662c8dee4b3931980a41fa3070a2f581213576925a6452281888c04c08071a321b03e708105f2396e404340eb10a672c3baddd810408852ac61c0a013065e291a56205268100423e283446131589811078119004cf49808210c6405196d87097baa302a3ca96c4b8e62913cfe844f244610944cc1e27d8ac5a62845204c116b2de04a34ed585909418742af32018a102168493c4545e25df240818b483286004aec0025cd831027a4941361109ff80216007109023c3c1c8005f920353e08811b0eb5d581a1b0ad25412c2a03609998743c5682230d440bb8b559a532d6e73c41b71036a26074509c18152316943ce24f4c694012aa9c3ea1940be7e3005a87bac84c3057152a076881a880950a21f27714c820404385d0a59802e26898d94191a106080f420b28d0617393a8130d4cd88263110080458c67a2d4f8c60017e536b82abc45140320f4b0c004d433d18eb17147022bce646528c050a43e6da015e235195c4299f03433283d06cdcdf20f32a43525e64cb54745a13155c5ef3337a01a25530ac04842bd9ba10ce4a6aa1281188bccb9038451a1e051514248c02e89483a6ca20881119165d00f2928a159c107157a626b2f8707668da978b04b143640e4218f60392423533129304196c308889f2d41886044b2cdd040048ce6a56b4351841df9142ae88b56c392a7013970df7010a07a22d63102a186e24309110c13c43430f81c833177282168b0b22179322b4afc71a6639380206311faba4ac211251a3e4aa6880921580c0fc6ba5e4449a8e201990b2304b42400469d088020544114812594a47372158105ab30a0968aeb524cd31580ae2cb209199111c5ddaba15245baa416dcd84840940e1c52a50430cb42c3c44542113924c31c51a828876125e0ec2e59426032c08ac50828301181735af8829fb0d0058da51c562502bc10c24ea59a102cc5714428a0420414315431c0eb809912302fe8e055582298c22ac54c5361e6a764218f24483110908c8890251509ca0b0b8e22ad115ba0478798172222e32420238c46fb529c8fa2968aa08aa802c3801fc67934d1004ab8d3038793488ea0c80c26f14032296b0c131044df404a82b26680574190aa198060c66b5c293915ea1d58ad352a6e249601032d051a459e00c08b5094a88ef0f2930c0590114367488dcb2844642112009137e003167cd9cf45c63c5a0c0f8714c442e4a81f7a3b0c8b2c5f1986923061e5ce70782c79b0a546c206408202372404042240239a2819423364e8266d108b21886a29080904098cae6c2d22234098d20eaa30b00f551326e8f53c8491987ea8c9a252e48b95430288e94961be51e22d29e835c54dc015282a13389627690b805a5059f058680ebc31213a61cf1119a62d421dca27031345bc478e1d47cba32d9cf914de2a494844e64532034d2ac8108baa048928fe4ca23209000998730291dae001c36d58c001a6403ccb80239962214004bd48842f5310711545c1f1b1acb063c0149d07f8901d45e4859944a90a2388c6d78212054430e082d207e4a48d19a26897524961ee0f636139c61ca4284f226c54612784138d608b5f10fe0ccb2404c7091e4021185b1e0e35f2c7a1085442d582f89b23305387720138423560b8008d0cc826801743243823b6d699a0c30027226e0d3890c4b820560c0a03a234e18b74e01960b719940008a8b8761e480300003f9028d84010698042084dbd10b938dc4c87641cfca48b40a3f1ee433a2090ac4cf3d92a35a684041ee207d29bd7e32b4aa7808511280106cac1a4a0d14489164d4c68401611e62e281 : Nat)

theorem tree_14_03_zero : tree_14_03.getBit 0 = true := by decide +kernel
theorem tree_14_03_cov : allCoverEven tree_14_03 14 11003 5495 0 = true := by decide +kernel

def tree_14_04 : Residues := (0x107e025c480d056fd3b5be2764e645ac6a819130474307aa736cb6ee2880580330c2a780c0eaa34a1424656523409495080d5b259d98fe36734a0f87ae81b0304e4c321729c13a290336e1718108910a7aa4cc0000112191a980840400162c0541cd0484d07560224991f480d264c4c28434e163d4162c185dcb0ea113a64482b0819550acf2838494082a707525345d04f892a043558f246a20b95e6a845de164150d86611fc70962082c06461b130c124a56024ac0d2a60a2a8a16a511380215ea994ea1aacbe2fc9eb263f94773484aff00888152a6c2fac260d1c8a6a01e9291f2fbe664c980b010499c90c095114929d719a4a88cb17b20ad41b3a422f5b3a035c194601848cd284046298412305b0c0119a09ce10d2121b7a1012493d2404b234998d26c848e265186843b485426003804005296c30d2760f529d000fc02a3408918dd141dcac38400d9eec9274c4b3b28794e21bec3b524d1605a83a6618121ec2759a10521406fc6e80099405765468d904c1043141a32818e69b7448204013b484a2b60a7c121e058e411d1ef4c319ced92ffeb285c4051463170a1b60b3080a48c840363a798106f6aba3a8063f32715746a10b9640016ef653244274d1cfc01b24040283ccc201d51452559de90028c8208739085055c3b6260203110e2366cc8105c87bd590744cf8c21e9942855ea3d80ca018914379dc000d4df720d926311cac84585c9a40442b2065eb56ed094c2120f00e5508480d1b6622f419452caed836b91a26310dc2e2edf729654e45bc2809d085025325a036c9b472307a4018e98e4103125c7037097185110979800ee0301668c59c245723f15d0236d080988047d3720f00520a393350026d1021c5a30130201f091788e01462820194c16d11586d03681868919179a94ad417122002205023bbec75597008a6950509b4e53427ce0923e4992c07150bc00a2095a69200821c98105060744211d260907d26019416b508da28fbe22d9c4c5812a01b02891234e0082862914c1b2b48d185f97ba901009b7d063d4ae81ac3cd2d4216dc64f1e2488cdd820021c62c700cac102a0096a4080153735412122c22805a4a334c2e4196ce0118450b61403733e985c7b7871a58ee8d67418b09129430139042a3e3412614d509983120834d58c44f0441ccc0681cd00362ff041329003d80a12113ae8443f98838cfef5242303a50025662234845701314d9472a9a3c04b3cb51510004d488a5e1dc9b858982b0805818168a02284c8b285040424ed4900a25c9b5255ae6e86897ec0d209edd462ae884d75a2a0906244b5fcd4440921984cb0230c98d4921f2ef200c20160914686f4312043376c6f1a6c021a55d3b0062140b44217682c478260b397ee40a328068b9498843e4689a2abc1c297adfa8ca83c380cb250204cc431a11aae2363b53293bb84020da154e9491035cd2db560420b0cf655aab1f30218d34ff4ac48fa2f520210701120a29b213000ca7104c320ea600181233809148110a4a712350585304560943560a079d68423e5dacfbf9eb20026a7c00f846092a004ba8624188b4006184a51100254e600624278c1d82c9a0310ba86e4880a8149ce38323696b619f6c42c54d92596500886482a641c43d1d1be24c4a333a1c0630180362494709403a000e2b84c46ade80c212baa6100009c2155a4aa11f26c160aa3a8240cd3ed2435a1d801171260208126249850b1381c0ca404e424bc25684615d90407c2eb090001b0fe6a80b21094d210085c1063010183aa8a846c062dc8ca10056b03614885a5e2028880c616c2629014031ec52e086a45409c606c197ea8e997b2727a5740be0abd042e6ec10050ae39873380466fa620294638172c26b3015143112049515acce84883d60955f141890ac2e22a034883d62303e2d0140824bc5a737d90255b : Nat)

theorem tree_14_04_zero : tree_14_04.getBit 0 = true := by decide +kernel
theorem tree_14_04_cov : allCoverEven tree_14_04 14 11087 5537 0 = true := by decide +kernel

def tree_14_05 : Residues := (0x158d8698f8632665879719940e0aa598c02b06c0a40619cd1a3e62a0560a16e71cf242159b17381eaa341b4324068ceec82350806a4c3e648e2a14c1a242a0118a0c2e400429529015916a4805f0522910470d5822bf1c330123aca974358013f721c09a006ca4a70143253010d14c550061447132011435b57339667228379188d0c027037d10ca01362ce4113b6290ab218d2fe9809d930cf111140181611eb82be895294bd58035432c12d5404261808084af1432a293ca20a258833347b0ca1c307293109ea8552a200e92138066b03049dd580781456a4041c4802587513be634e4688c40154301b06060808ae29481a2dba93a92530e3d6e07cad096293eac3890d557056212ad476d2fc4810f2a2425362ac82860626a301a12310ac0d8800c180882db745ae9240096c002c005a4670072322cc40f110186e70308030006e1769df30a892556b0d62629415b4b223a0c8000ed3808a987996a880cb464b7844456801801b06ce07215c4c0d85236131c9a2c10b40140990168fc2182e10f61b64a758a034c2b4341299140038f250927d225c6c940384f2cd65cd7b9cf9584204b8583c75a108191308210b29940a9b2381a2a181c718c20b2331d750a80b7b82add5944102ce80611536ec8099321c14a2b67290d2dc20521e84430038762251b1ab1d0d86614c101e741a14468002332c0194042537274626906ca2a34308208c12f65019bc70084b86c1fe42ea2787e4249da68d4834094a920a9b49a8540069a59247c27fc2cb234b5b27aa60656a069e0a5914d201840c5b128458e6c8035fb43b3f51938202aa2661c357522823ce1c049610e4114e5af60d4900182a885b86490ca24949ba09585010b110186bdd821b98258a4efbfe61cd002142b0aa17fa740a74a1b840c4871854c9104c76e25718001249a04037418099b600bc74e9000c400ca34c01feebf080183c2c8517738a81e053d5d80214246c6f4e1f32cb0870e7e87c0e04f0e8ec581858020e03b0eae6800a00a948133059134611a808ee88101a33c003814d44686e43d2ccb56eac0fa2892080b502a804091830b10c858f00205c741f94c05668037c024e334ab97332d058be0368c2006136c81b4a13c2210c1912584a79c49d5a50a5181a3820bc527f4f0fa8481e63b030338cd6b2c40050208781beb3ac02266b82b4840a42c2ae0482300e45a2005b01cd9d3189290161c42912bd340fc0f0c5b319a174f09a09baa8d22c5014045093198150f89812398d631110524c02750c6dbd7182d1eb256040c9e95e3042c006bd45f0b528715b766682544003028aa4404a3a5124032d34131150cac9d4eab2959c78a713034264b21a44515ae4c71144443a1802b06bc3091e19a8e0cd462933255029242f5a983fdc4b06b87b8ef841078310c33a05cc8c77462a100571ea40f071aebc12b972ac7636982c440000132051625414b40b2625817c615dc85b823428b9c505aa4c0676e3ac848e16f5d0a8c6fe0c11471b50268cf3d2034448586194bd4c942b308174392880334004bc44064330f410f991956eb8a29f1169892180d1352842986289040acc663aca530f21a21b5937f1258281213022174d162026e9c48e0e99a62d090526c8102323fac031abad098ccdca8410827a62150507210d6ac176e6ee1c086677c3b116100775ca1c92ae4053cccf702e4a9a454108a80d5f998276b3aca20e954658790101108268840b8c8c08131a0a360190d709f9ad1158958aa0dcc725762045569e8c9a41ab5007719992b023c8112071a4feeb4a0309224242511396f05aa64642256d528926144907409ac055281b8563c5264b081c541eddc900c98301e850a4884851864a8261d20687f98d50a0496a6813043308114b385a662340b6c5295105465a3366c09645045344849e4025201d7 : Nat)

theorem tree_14_05_zero : tree_14_05.getBit 0 = true := by decide +kernel
theorem tree_14_05_cov : allCoverEven tree_14_05 14 11047 5517 0 = true := by decide +kernel

def tree_14_06 : Residues := (0x2284c80443092995268894e08340a055b64014a40bb0f002af8c4ec250b1102d588a4908b86052ba83088986faadc8870e10ab842272291199a26a116c4d3006f34500a0d0050800900d2e6fd188d5f88495708bd00133046e450b2e0bd12215f82654ed0a6983014040a2738ad5a46c18832208640f740ad2b019934127545aa24382251ca46b21b9804dc41b6a0b823cc11bf59f1c4a3910a2d4d74a064cac0050501183eb934877606f36349e0304b0a8203d1414450b218a8cfa55bb02d993910ca846488200b9119dd962054a608c4421fc99a10606eb1c7b5607264e15469201fd5e470b20e1a90cce2105f07c503e97b46d4ca798272a2032d7b34209554452063efe901e850214ad0b12c912671e23382f85d5e2018822d386735d06493f6dd081033c5e68d43e05446b80b345400c0e1da3063bca614018a828a61204ba800e68f32a973a28b4845895c0425782228657a1241e3e2444166c6059f11a08250870f07ba51138d48a5b2281802dd4af381897f804c488040018e02f869b5c08fd7e83580b2411d5f2a220954660271c36cc496f20540e1c48636e7832082022034520eab0dbe8631b3115141212020a81b58af04410cbd206cea28e08c1601a3118be144e7531d72805c296136570da2b28f10de040a407b8ac76e085623313a940d2c052e0e1a17b82102908797130ab044261a0b054aa6480332af905a4b69d9c3dd0041691976e4e7de1976329104105ea41668eea0caa403ecc3596d782c9db213ae07523ad44425197a5acc15d9e00821d0d43284dd63aa4400111684ffc573168ba4ec81b95d5c71656e92ec504284942533b6583103502238738082ed43014092300c334610958640d4070b625000994c2770a405e13e168bc0041d0c428b349e10b20a00f40028222ad8838cc6439158945716c8a58019e6e0d06128408885988c98782f051302450a2b409500c09b9ca046ba0a30c8422885410c54313b063b0310112a100b5519fee109c111265a6c65481908515fb9c904a8dc5e11f49a235b0ec53451c93e1d803ca3fe4f32480a90393064b616856c024849354e15be047850eaa1ca400000222135580712c0d8d2047e1a6fedf20c5ea85c222013350e85fa57805556947886898f7380d8b8fa52a1a80a30001b7d4c0d1013b000c83500ece800704010851912452b3c7dc55d30cf8ee18408324cf012e1fce880040019d4b88830c30444489d0b5e519aa8482b6c40c454e1405257e14672dce108802504046e14219a620762840c114c491cc70595c0608a25bc15a7ca4245820731402196111e31631a9da88123824fc1ed5111c0b07aa4006a8a1410fcc90e8c292c597b04086ca430bc86d341ee0341a08221b2322588c5123e4025861f22b637685078a054aa3c8890d792c21801e36832208c10d0e05411886a082e405c5d5804cc528456507a034c522068028906e908c8a986c024636b4d47fb488f4ec151960d9c75d30e133d9a515079303a136f0d01b49712441142506a872110509b004d582c230d307d0fb56027f37bdf8ce80b7aa49859065401380881f081083984588265b886f692963231828968051d40c8a2480919ac6142690369a5c8953880a0a97081d88a84cdae07d9555e59aa1040dace81a85051440a1ee273105c6158044802c9d650510b26e2abc0a191d7199007c00998c80c088ed80394c2e65ab08d0b97c1291591e1e0480952046481d21c1252d45c11d826ae28d4972308c5b4cdfa5c4471a50828c0e3b2081f22281e220062691a75bea9493dd85e384f4806709cc59633269d8283502797d467988a57027004f0c10432c006294a6441b822d21137818c5f088c8401a120a586011c336480eb428342bc0452ac804d0017831c185a076604844d9404d448868b92cf839b22b22981190c00cce9466224d3 : Nat)

theorem tree_14_06_zero : tree_14_06.getBit 0 = true := by decide +kernel
theorem tree_14_06_cov : allCoverEven tree_14_06 14 11059 5523 0 = true := by decide +kernel

def tree_14_07 : Residues := (0x16608ca08ac5161044015b280f0007e8e25f14faa47a200af90470931300930701bef155409da029e6612c442157544ce1e238a681d0298b83516410017a16c0500e0f9a46000fc324ab8f0103208d4e3ac71bb44961030980a0959706493c282a5919457a0828a47660a8452921171003009cc7acb8ab09cc7e4402a95dd40b55c76bb1d651c30a055137a78901588c1ed4325dcd404299348c7e328809357bc1883e61c207673737444800004c67ec084a004351d1262e8335a5a875e1224802262802e3e0e3684476465234018c99cb2545005db2e21514be8006e37b16df8805a871ce2493beee2664819ba9e801cd98b5b0a11606b28109044d229216704c6b7ab23c4408851b8e89c2d34a101944da923c0188e9357011821fc8056572ed1520532230899e09a9e43579433000d10027548e10880ed0d1a640108308a8a867d57c85395ca40351d813886b9851cb41d0952a5444352381c6adc06a44c8928b509b5556ab010c00f086a2aa15a41a71db0e2aa10b0b01c8207844850e3a76b1100296aa5490381002da0858ba1150c610658e5564d0b5055c7a304604302cb41908204a12cb86409714720320b00891399dc725a23f4441419104334c0c9a6ee0cdd35d218052d5c8421db41144a0445d043519f02a18557d26b2b15c2ea9a67a023008c59e15819656c11003d19953460c0306d25ee62624cd820ea8a885559e0100ae649a30e67a4e25980ae44c22a922d068a102d6846702828478b8905a844161aa2460e512306a9003e15c123526ed489c94443e0130da831341610222590c62022e889428149660540a678d251002097110e816758f2a04417222e029a427913fa051d52210908910697c564a014d420020a48b74901b8ffb9904348d96221508db0a52e0b16f04b17ce52722020e8e0ce492148570240042431362fab9252139bda708254824b6ab14714c0130fa49a99e127d042981428a90a3630a80500b8a1a67158d596dae4389f4266ff860819a10ea9ae4441843521c134d519b68802a18504a243842cf421041c38ae48e114d07217e236b883a956d5881325082919081c4a22260a32afc4c48610ce452101022050c883005c5d1a606140cf90bbcc410246c07188063502c660a18e63028c2103b773b0e6aa320cd487e00140e206269023033d84de1c3a9862268308659630b45301227744d34e22385805240528526518702489fb10418614801a38387f843818522465894fc118f222fd4e3c3f0ee33ead2070f4619de8a7b165abb2b676812f8248c2c8e44182c18234662665008418715452e045c02808260a144d089698232ce0204d32ec2371a14c5c00a2289a52268409f3b028973b332b324f10a8a663010580948508918ad9eac154eb6c820711031463c400033a2413eb19be2000066c4c43ae8006ea6f27b800a741d226092b63b104a4c9186c898e2b50d89d1014e3d0cc923a00669fe20c498606349d096a03bb69b99a8100a5450cb8c39605f00a89a033106649000156862864eba90c2065d11bf1037208ab11c005248c7091c7c36d080a7f11e778d058af32d075574317279b23400f221db7611d7f322812e0759c7c1874a30a78f86237a4a620a466c43d6351928f0d96a8e838d855ffc8c0570bf00bb23d9f61640de34280952a34806c6526cf033829d52763974ec3a0f9638485800526113449147ed2a7fc3e34ec1320c03c5064d6c8a0946a01e4dd837d911903f00022898050a1a10faf8fd986400080acbb4353a808f253b353824fc26efe9fca26c265db08d300211b1838021720c585a18728546680578502eb15688bcb8333e922583583d34db12b050e7d42920c3812617f21720d4030051101600926161d0a4211091fb522038ed9600c904d664252053e62d2e830892534000f11cc7091a44c72d55c14a26700004d0194ae93f173c4817964e13f7f85f : Nat)

theorem tree_14_07_zero : tree_14_07.getBit 0 = true := by decide +kernel
theorem tree_14_07_cov : allCoverEven tree_14_07 14 11197 5592 0 = true := by decide +kernel

def checks_14 : List (ℕ × Residues) :=
  [(11069, tree_14_00), (11093, tree_14_01), (11071, tree_14_02), (11003, tree_14_03), (11087, tree_14_04), (11047, tree_14_05), (11059, tree_14_06), (11197, tree_14_07)]

theorem pass_14_ok : filterTreePassMulti 226846092066594154386367760848987 checks_14 10999 2 1 [] = [14, 15] := by decide +kernel

end SuranyiSieve

namespace SuranyiSieve

set_option maxHeartbeats 1400000 in
private lemma checks_5_ok : ∀ x ∈ checks_5,
    1 < x.1 ∧ x.1 ∣ 58666017264488536642144195040682393388006621008633404871558640741 ∧ allCover x.2 5 x.1 x.1 0 = true := by
  intro x hx
  simp only [checks_5, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, allCover_of_odd tree_5_00 5 11093 (by decide) (by decide) tree_5_00_zero tree_5_00_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_5_01 5 11113 (by decide) (by decide) tree_5_01_zero tree_5_01_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_5_02 5 11047 (by decide) (by decide) tree_5_02_zero tree_5_02_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_5_03 5 11117 (by decide) (by decide) tree_5_03_zero tree_5_03_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_5_04 5 11003 (by decide) (by decide) tree_5_04_zero tree_5_04_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_5_05 5 11087 (by decide) (by decide) tree_5_05_zero tree_5_05_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_5_06 5 11083 (by decide) (by decide) tree_5_06_zero tree_5_06_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_5_07 5 11059 (by decide) (by decide) tree_5_07_zero tree_5_07_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_5_08 5 11071 (by decide) (by decide) tree_5_08_zero tree_5_08_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_5_09 5 11057 (by decide) (by decide) tree_5_09_zero tree_5_09_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_5_10 5 11027 (by decide) (by decide) tree_5_10_zero tree_5_10_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_5_11 5 11069 (by decide) (by decide) tree_5_11_zero tree_5_11_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_5_12 5 11171 (by decide) (by decide) tree_5_12_zero tree_5_12_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_5_13 5 11677 (by decide) (by decide) tree_5_13_zero tree_5_13_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_5_14 5 11897 (by decide) (by decide) tree_5_14_zero tree_5_14_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_5_15 5 11177 (by decide) (by decide) tree_5_15_zero tree_5_15_cov⟩

private lemma solve_k5 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 11000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 5, (B + 1 + i)) : False := by
  have hmem := filterTreePassMulti_mem 58666017264488536642144195040682393388006621008633404871558640741 (by decide) checks_5 5 checks_5_ok 10999 2 1 [] A B (by decide) (by decide) hA2 (by omega) hEq
  rw [pass_5_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 5, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 5, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

set_option maxHeartbeats 1400000 in
private lemma checks_8_ok : ∀ x ∈ checks_8,
    1 < x.1 ∧ x.1 ∣ 228874285238693708422878647456303 ∧ allCover x.2 8 x.1 x.1 0 = true := by
  intro x hx
  simp only [checks_8, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, allCover_of_even tree_8_00 8 11003 (by decide) (by decide) tree_8_00_zero tree_8_00_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_8_01 8 11113 (by decide) (by decide) tree_8_01_zero tree_8_01_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_8_02 8 11117 (by decide) (by decide) tree_8_02_zero tree_8_02_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_8_03 8 11057 (by decide) (by decide) tree_8_03_zero tree_8_03_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_8_04 8 11027 (by decide) (by decide) tree_8_04_zero tree_8_04_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_8_05 8 11047 (by decide) (by decide) tree_8_05_zero tree_8_05_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_8_06 8 11083 (by decide) (by decide) tree_8_06_zero tree_8_06_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_8_07 8 11279 (by decide) (by decide) tree_8_07_zero tree_8_07_cov⟩

private lemma solve_k8 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 11000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 8, (B + 1 + i)) : False := by
  have hmem := filterTreePassMulti_mem 228874285238693708422878647456303 (by decide) checks_8 8 checks_8_ok 10999 2 1 [] A B (by decide) (by decide) hA2 (by omega) hEq
  rw [pass_8_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 8, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 8, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

set_option maxHeartbeats 1400000 in
private lemma checks_11_ok : ∀ x ∈ checks_11,
    1 < x.1 ∧ x.1 ∣ 53969618690007324167120532214224283903210802107606616981994734573 ∧ allCover x.2 11 x.1 x.1 0 = true := by
  intro x hx
  simp only [checks_11, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, allCover_of_odd tree_11_00 11 11057 (by decide) (by decide) tree_11_00_zero tree_11_00_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_11_01 11 11047 (by decide) (by decide) tree_11_01_zero tree_11_01_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_11_02 11 11093 (by decide) (by decide) tree_11_02_zero tree_11_02_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_11_03 11 11087 (by decide) (by decide) tree_11_03_zero tree_11_03_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_11_04 11 11113 (by decide) (by decide) tree_11_04_zero tree_11_04_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_11_05 11 11069 (by decide) (by decide) tree_11_05_zero tree_11_05_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_11_06 11 11117 (by decide) (by decide) tree_11_06_zero tree_11_06_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_11_07 11 11071 (by decide) (by decide) tree_11_07_zero tree_11_07_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_11_08 11 11003 (by decide) (by decide) tree_11_08_zero tree_11_08_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_11_09 11 11059 (by decide) (by decide) tree_11_09_zero tree_11_09_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_11_10 11 11027 (by decide) (by decide) tree_11_10_zero tree_11_10_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_11_11 11 11083 (by decide) (by decide) tree_11_11_zero tree_11_11_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_11_12 11 11119 (by decide) (by decide) tree_11_12_zero tree_11_12_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_11_13 11 11279 (by decide) (by decide) tree_11_13_zero tree_11_13_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_11_14 11 11321 (by decide) (by decide) tree_11_14_zero tree_11_14_cov⟩
  · exact ⟨by decide, by decide, allCover_of_odd tree_11_15 11 11239 (by decide) (by decide) tree_11_15_zero tree_11_15_cov⟩

private lemma solve_k11 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 11000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 11, (B + 1 + i)) : False := by
  have hmem := filterTreePassMulti_mem 53969618690007324167120532214224283903210802107606616981994734573 (by decide) checks_11 11 checks_11_ok 10999 2 1 [] A B (by decide) (by decide) hA2 (by omega) hEq
  rw [pass_11_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 11, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 11, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

set_option maxHeartbeats 1400000 in
private lemma checks_14_ok : ∀ x ∈ checks_14,
    1 < x.1 ∧ x.1 ∣ 226846092066594154386367760848987 ∧ allCover x.2 14 x.1 x.1 0 = true := by
  intro x hx
  simp only [checks_14, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, allCover_of_even tree_14_00 14 11069 (by decide) (by decide) tree_14_00_zero tree_14_00_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_14_01 14 11093 (by decide) (by decide) tree_14_01_zero tree_14_01_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_14_02 14 11071 (by decide) (by decide) tree_14_02_zero tree_14_02_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_14_03 14 11003 (by decide) (by decide) tree_14_03_zero tree_14_03_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_14_04 14 11087 (by decide) (by decide) tree_14_04_zero tree_14_04_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_14_05 14 11047 (by decide) (by decide) tree_14_05_zero tree_14_05_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_14_06 14 11059 (by decide) (by decide) tree_14_06_zero tree_14_06_cov⟩
  · exact ⟨by decide, by decide, allCover_of_even tree_14_07 14 11197 (by decide) (by decide) tree_14_07_zero tree_14_07_cov⟩

private lemma solve_k14 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 11000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 14, (B + 1 + i)) : False := by
  have hmem := filterTreePassMulti_mem 226846092066594154386367760848987 (by decide) checks_14 14 checks_14_ok 10999 2 1 [] A B (by decide) (by decide) hA2 (by omega) hEq
  rw [pass_14_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 14, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 14, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

lemma suranyi_mod2_le_11000 {A B k : ℕ} (hk : k ∈ [5, 8, 11, 14])
    (hA2 : 2 ≤ A) (hA_le : A ≤ 11000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i)) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact solve_k5 hA2 hA_le hAB hEq
  · exact solve_k8 hA2 hA_le hAB hEq
  · exact solve_k11 hA2 hA_le hAB hEq
  · exact solve_k14 hA2 hA_le hAB hEq

end SuranyiSieve

theorem OMA.solution : OMA.R_mse_2148523_R3.H3 := by
  intro A B k hA hAB hk he
  rcases hk with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨hs, ha⟩ | ⟨hs, ha⟩ | ⟨hs, ha⟩
  · exfalso
    apply SuranyiSieve.suranyi_k2_le_45000 hA ha hAB
    simpa [Finset.prod_range_succ, mul_assoc] using he
  · exfalso
    apply SuranyiSieve.suranyi_k4_le_15000 hA ha hAB
    simpa [Finset.prod_range_succ, mul_assoc] using he
  · exact SuranyiSieve.suranyi_mod0_le_6000 hs hA ha hAB he
  · exact (SuranyiSieve.suranyi_mod1_le_10000 hs hA ha hAB he).elim
  · exact (SuranyiSieve.suranyi_mod2_le_11000 hs hA ha hAB he).elim
