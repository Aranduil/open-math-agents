import OMAStatements.S_oeis_a379204

/-!
Proof of both conjectures on OEIS A379204.

1. Existence: since `A.coeff (r + 1)` depends only on `A.coeff j` for `j ≤ r`, strong
   recursion defines `A` satisfying `SatisfiesA379204 A`.
2. Mod-4 reduction via `ψ : PowerSeries ℤ →+* PowerSeries (ZMod 4)`:
   - For `n ≥ 1`, `ψ (posTerm A n) = (ψ A) ^ ((n + 1) ^ 2)`.
   - For `m ≥ 2`, `ψ (invOneAdd (4 * A^m)) = 1`, so `ψ (negTerm A m) = (ψ A) ^ ((m - 1) ^ 2)`.
   - Pairing `n = k - 1` (`k ≥ 2`) with `m = k + 1` (`k ≥ 2`), plus `5 * A` with `negTerm A 2`
     (`m = 2`, `k = 1`), gives for every `r : ℕ`:
     `(A.coeff (r + 1) : ZMod 4) = (if r = 0 then 1 else 0) + 2 * ∑_{k=1}^{r} ((ψ A) ^ (k^2)).coeff r`.
   - Reducing mod 2 immediately gives `A.coeff 1 ≡ 1 (mod 2)` and `A.coeff (r + 1) ≡ 0 (mod 2)`
     for `r ≥ 1`, i.e., `A ≡ X (mod 2)`.
   - Hence `2 * ((ψ A) ^ (k^2)).coeff r = 2 * (X ^ (k^2)).coeff r` in `ZMod 4`, so for all `r ≥ 1`,
     `(A.coeff (r + 1) : ZMod 4) = 2` iff `r = k^2` for some `k ≥ 1`, else `0`.
-/

namespace A379204Proof

open Finset PowerSeries OMA.S_oeis_a379204

private lemma coeff_mul_eq_of_prefix {A₁ A₂ B₁ B₂ : PowerSeries ℤ} {n : ℕ}
    (h1 : ∀ j ≤ n, A₁.coeff j = B₁.coeff j) (h2 : ∀ j ≤ n, A₂.coeff j = B₂.coeff j) :
    ∀ k ≤ n, (A₁ * A₂).coeff k = (B₁ * B₂).coeff k := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

private lemma coeff_pow_eq_of_prefix {A B : PowerSeries ℤ} {n : ℕ}
    (h : ∀ j ≤ n, A.coeff j = B.coeff j) :
    ∀ e k : ℕ, k ≤ n → (A ^ e).coeff k = (B ^ e).coeff k := by
  intro e
  induction e with
  | zero => intro k _; simp
  | succ e ih =>
    intro k hk
    rw [pow_succ, pow_succ]
    exact coeff_mul_eq_of_prefix ih h k hk

private lemma coeff_invOneAdd_eq_of_prefix {F G : PowerSeries ℤ} {n : ℕ}
    (h : ∀ j ≤ n, F.coeff j = G.coeff j) :
    ∀ k ≤ n, (invOneAdd F).coeff k = (invOneAdd G).coeff k := by
  intro k hk
  unfold invOneAdd
  rw [coeff_mk, coeff_mk]
  apply sum_congr rfl
  intro j _
  exact coeff_pow_eq_of_prefix (fun i hi => by simp [map_neg, h i hi]) j k hk

private lemma coeff_posTerm_eq_of_prefix {A B : PowerSeries ℤ} {r n : ℕ}
    (h : ∀ j ≤ r, A.coeff j = B.coeff j) :
    (posTerm A n).coeff r = (posTerm B n).coeff r := by
  unfold posTerm
  have h1 := coeff_pow_eq_of_prefix h (n + 1)
  have h2 : ∀ j ≤ r, (A ^ n + 4).coeff j = (B ^ n + 4).coeff j := by
    intro j hj; simp [map_add, coeff_pow_eq_of_prefix h n j hj]
  exact coeff_mul_eq_of_prefix h1 (coeff_pow_eq_of_prefix h2 (n + 1)) r le_rfl

private lemma coeff_negTerm_eq_of_prefix {A B : PowerSeries ℤ} {r m : ℕ}
    (h : ∀ j ≤ r, A.coeff j = B.coeff j) :
    (negTerm A m).coeff r = (negTerm B m).coeff r := by
  unfold negTerm
  have h1 := coeff_pow_eq_of_prefix h ((m - 1) ^ 2)
  have h4 : ∀ j ≤ r, ((4 : PowerSeries ℤ) * A ^ m).coeff j = ((4 : PowerSeries ℤ) * B ^ m).coeff j :=
    coeff_mul_eq_of_prefix (fun _ _ => rfl) (coeff_pow_eq_of_prefix h m)
  exact coeff_mul_eq_of_prefix h1 (coeff_pow_eq_of_prefix (coeff_invOneAdd_eq_of_prefix h4) (m - 1)) r le_rfl

-- The next coefficient only depends on the already constructed prefix.
private noncomputable def step (A : PowerSeries ℤ) (r : ℕ) : ℤ :=
  (if r = 0 then 1 else 0) + 5 * A.coeff r +
    (∑ n ∈ Icc 1 r, (posTerm A n).coeff r) +
    (∑ m ∈ Icc 2 (r+1), (negTerm A m).coeff r)

private lemma step_congr {A B : PowerSeries ℤ} {r : ℕ}
    (h : ∀ j ≤ r, A.coeff j = B.coeff j) : step A r = step B r := by
  unfold step
  rw [h r le_rfl]
  exact congrArg₂ (· + ·)
    (congrArg (_ + ·) (sum_congr rfl fun _ _ => coeff_posTerm_eq_of_prefix h))
    (sum_congr rfl fun _ _ => coeff_negTerm_eq_of_prefix h)

private noncomputable def a : ℕ → ℤ
  | 0 => 0
  | r+1 => step (mk fun i => if _h : i ≤ r then a i else 0) r
termination_by n => n

private lemma exists_solution : ∃ A : PowerSeries ℤ, SatisfiesA379204 A := by
  refine ⟨mk a,by rw [coeff_mk,a],fun r => ?_⟩
  rw [coeff_mk,a]
  apply step_congr (B := mk a)
  intro i hi
  rw [coeff_mk,dif_pos hi,coeff_mk]

private lemma coeff_pow_eq_zero_of_lt {F : PowerSeries ℤ} (hF : F.coeff 0 = 0) :
    ∀ e k : ℕ, k < e → (F ^ e).coeff k = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply] at hF
  exact fun e => X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hF) e)

private lemma four : (4 : PowerSeries (ZMod 4)) = 0 :=
  (congrArg C (by decide : (4:ZMod 4) = 0)).trans (map_zero C)

private lemma map4_posTerm (A : PowerSeries ℤ) (n : ℕ) :
    map (Int.castRingHom (ZMod 4)) (posTerm A n) =
    (map (Int.castRingHom (ZMod 4)) A) ^ ((n + 1) ^ 2) := by
  unfold posTerm
  simp only [map_mul, map_pow, map_add, map_ofNat]
  rw [four, add_zero, ← pow_mul, ← pow_add]
  congr 1; ring

private lemma map4_invOneAdd_four_mul (F : PowerSeries ℤ) :
    map (Int.castRingHom (ZMod 4)) (invOneAdd (4*F)) = 1 := by
  ext k
  rw [coeff_map, invOneAdd, coeff_mk, map_sum, sum_range_succ']
  have z (j : ℕ) : Int.castRingHom (ZMod 4) (coeff k ((-(4*F))^(j+1))) = 0 := by
    rw [← coeff_map,map_pow,map_neg,map_mul,map_ofNat,four,zero_mul,neg_zero,
      zero_pow (by omega),map_zero]
  simp [z]

private lemma map4_negTerm (A : PowerSeries ℤ) (m : ℕ) :
    map (Int.castRingHom (ZMod 4)) (negTerm A m) =
    (map (Int.castRingHom (ZMod 4)) A) ^ ((m - 1) ^ 2) := by
  unfold negTerm
  simp only [map_mul, map_pow, map4_invOneAdd_four_mul, one_pow, mul_one]

private lemma coeff_mod4_formula {A : PowerSeries ℤ} (hA : SatisfiesA379204 A) (r : ℕ) :
    ((A.coeff (r + 1) : ℤ) : ZMod 4) =
      (if r = 0 then (1 : ZMod 4) else 0) +
      2 * ∑ k ∈ Icc 1 r,
        ((map (Int.castRingHom (ZMod 4)) A) ^ (k ^ 2)).coeff r := by
  let ψ : PowerSeries ℤ →+* PowerSeries (ZMod 4) := map (Int.castRingHom (ZMod 4))
  have hψ_coeff : ∀ (F : PowerSeries ℤ) (j : ℕ), ((F.coeff j : ℤ) : ZMod 4) = (ψ F).coeff j := by
    intro F j; exact (coeff_map (Int.castRingHom (ZMod 4)) j F).symm
  have h := congrArg (fun z : ℤ => (z : ZMod 4)) (hA.2 r)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat] at h
  rw [h]
  have hpos : ∑ n ∈ Icc 1 r, ((posTerm A n).coeff r : ZMod 4) =
      ∑ k ∈ Icc 2 (r + 1), ((ψ A) ^ (k ^ 2)).coeff r := by
    apply sum_bij (fun n _ => n + 1)
    · intro n hn; rw [mem_Icc] at hn ⊢; omega
    · intro a _ b _ heq; omega
    · intro k hk; rw [mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro n _
      rw [hψ_coeff, map4_posTerm]
  have hneg : ∑ m ∈ Icc 2 (r + 1), ((negTerm A m).coeff r : ZMod 4) =
      ∑ k ∈ Icc 1 r, ((ψ A) ^ (k ^ 2)).coeff r := by
    apply sum_bij (fun m _ => m - 1)
    · intro m hm; rw [mem_Icc] at hm ⊢; omega
    · intro a ha b hb heq; rw [mem_Icc] at ha hb; omega
    · intro k hk; rw [mem_Icc] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro m _
      rw [hψ_coeff, map4_negTerm]
  rw [hpos, hneg]
  cases r with
  | zero =>
    have h0 : (ψ A).coeff 0 = 0 := by rw [← hψ_coeff, hA.1]; simp
    have h1 : Icc 1 0 = ∅ := by decide
    have h2 : Icc 2 1 = ∅ := by decide
    rw [h1, h2, sum_empty, hψ_coeff, h0]
    simp
  | succ r' =>
    set r := r' + 1
    have htop : ((ψ A) ^ ((r + 1) ^ 2)).coeff r = 0 := by
      have hlt : r < (r + 1) ^ 2 := by nlinarith
      rw [← map_pow, ← hψ_coeff, coeff_pow_eq_zero_of_lt hA.1 ((r + 1) ^ 2) r hlt]
      simp
    have hsplit_pos : Icc 2 (r + 1) = insert (r + 1) (Icc 2 r) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnot_top : r + 1 ∉ Icc 2 r := by simp only [mem_Icc]; omega
    rw [hsplit_pos, sum_insert hnot_top, htop, zero_add]
    have hsplit_neg : Icc 1 r = insert 1 (Icc 2 r) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnot_one : 1 ∉ Icc 2 r := by simp only [mem_Icc]; omega
    rw [hsplit_neg, sum_insert hnot_one, one_pow, pow_one, hψ_coeff]
    have h5 : (5 : ZMod 4) = 1 := by decide
    rw [h5, one_mul]
    ring

private lemma coeff_even {A : PowerSeries ℤ} (hA : SatisfiesA379204 A) :
    ∀ n : ℕ, 1 < n → Even (A.coeff n) := by
  intro n hn
  have h := coeff_mod4_formula hA (n - 1)
  rw [show n - 1 + 1 = n by omega, if_neg (by omega), zero_add] at h
  have h2dvd : (2 : ℤ) ∣ A.coeff n := by
    have hmod2 : ((A.coeff n : ℤ) : ZMod 2) = 0 := by
      have hcast := congrArg (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) h
      simp only [map_intCast, map_mul, map_ofNat] at hcast
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul] at hcast
      exact hcast
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hmod2
  obtain ⟨q, hq⟩ := h2dvd
  exact ⟨q, by omega⟩

private lemma coeff_mod4_char {A : PowerSeries ℤ} (hA : SatisfiesA379204 A) :
    ∀ n : ℕ, 1 ≤ n → (A.coeff n % 4 = 2 ↔ ∃ k : ℕ, 1 < k ∧ n = (k - 1) ^ 2 + 1) := by
  let φ : PowerSeries ℤ →+* PowerSeries (ZMod 2) := map (Int.castRingHom (ZMod 2))
  have hA1_odd : ((A.coeff 1 : ℤ) : ZMod 2) = 1 := by
    have h := coeff_mod4_formula hA 0
    have h1 : Icc 1 0 = ∅ := by decide
    rw [h1, sum_empty, mul_zero, add_zero, if_pos rfl] at h
    have hc := congrArg (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) h
    simpa using hc
  have hφA : φ A = X := by
    ext j
    rw [coeff_map, coeff_X]
    cases j with
    | zero => rw [if_neg (by decide), hA.1]; simp
    | succ j' =>
      cases j' with
      | zero => rw [if_pos rfl]; exact hA1_odd
      | succ j'' =>
        rw [if_neg (by omega)]
        obtain ⟨q, hq⟩ := coeff_even hA (j'' + 2) (by omega)
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨q, by rw [show j'' + 1 + 1 = j'' + 2 by omega, hq]; ring⟩
  have h2mul : ∀ (k r : ℕ),
      (2 : ZMod 4) * ((map (Int.castRingHom (ZMod 4)) A) ^ (k ^ 2)).coeff r =
      (2 : ZMod 4) * (if r = k ^ 2 then 1 else 0) := by
    intro k r
    have hcoeff_mod2 : (((A ^ (k ^ 2)).coeff r : ℤ) : ZMod 2) = if r = k ^ 2 then 1 else 0 := by
      have h1 : (φ (A ^ (k ^ 2))).coeff r = ((X : PowerSeries (ZMod 2)) ^ (k ^ 2)).coeff r := by
        rw [map_pow, hφA]
      rw [coeff_map, coeff_X_pow] at h1
      exact h1
    have hcast4 : ((map (Int.castRingHom (ZMod 4)) A) ^ (k ^ 2)).coeff r =
        (((A ^ (k ^ 2)).coeff r : ℤ) : ZMod 4) := by
      rw [← map_pow, coeff_map]; rfl
    rw [hcast4]
    let c : ℤ := if r=k^2 then 1 else 0
    let a := coeff r (A ^ (k ^ 2))
    have t : (a:ZMod 2) = (c:ZMod 2) := by simpa [a,c] using hcoeff_mod2
    have d := (ZMod.intCast_eq_intCast_iff a c 2).mp t
    have e : (2*a:ℤ) ≡ 2*c [ZMOD ((4:ℕ):ℤ)] := by
      rw [Int.ModEq] at d ⊢
      omega
    simpa [a,c] using (ZMod.intCast_eq_intCast_iff _ _ 4).mpr e
  intro n hn
  cases n with
  | zero => omega
  | succ r =>
    have h4 := coeff_mod4_formula hA r
    rw [mul_sum] at h4
    have hsum : ∑ k ∈ Icc 1 r,
        (2 : ZMod 4) * ((map (Int.castRingHom (ZMod 4)) A) ^ (k ^ 2)).coeff r =
        if 1 ≤ r ∧ IsSquare r then (2 : ZMod 4) else 0 := by
      rw [sum_congr rfl (fun k _ => h2mul k r)]
      by_cases hcond : 1 ≤ r ∧ IsSquare r
      · rw [if_pos hcond]
        obtain ⟨hr1, ⟨s, hs⟩⟩ := hcond
        have hs1 : 1 ≤ s := by nlinarith
        have hsr : s ≤ r := by nlinarith
        rw [sum_eq_single s]
        · rw [if_pos (by rw [hs, sq]), mul_one]
        · intro k _ hks
          rw [if_neg, mul_zero]
          intro heq
          have : k * k = s * s := by rw [← sq, ← heq, hs]
          rcases lt_trichotomy k s with hlt | heq' | hgt
          · nlinarith
          · exact hks heq'
          · nlinarith
        · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨hs1, hsr⟩)).elim
      · rw [if_neg hcond]
        apply sum_eq_zero
        intro k hk
        rw [mem_Icc] at hk
        rw [if_neg, mul_zero]
        intro heq
        exact hcond ⟨by omega, ⟨k, by rw [heq, sq]⟩⟩
    rw [hsum] at h4
    have hZ4 (z c : ℤ) (hc0 : 0 ≤ c) (hc4 : c < 4) :
        (z:ZMod 4) = (c:ZMod 4) ↔ z % 4 = c := by
      rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]
      simp [Int.emod_eq_of_lt hc0 hc4]
    cases r with
    | zero =>
      have h0not : ¬ (1 ≤ (0 : ℕ) ∧ IsSquare (0 : ℕ)) := fun h => absurd h.1 (by decide)
      simp only [↓reduceIte, h0not, add_zero] at h4
      have hm1 : A.coeff 1 % 4 = 1 := (hZ4 (A.coeff 1) 1 (by omega) (by omega)).mp (by simpa using h4)
      constructor
      · intro hm2; simp only [zero_add] at hm2; exfalso; omega
      · rintro ⟨k, hk1, hk2⟩
        have hkm1 : 1 ≤ k - 1 := by omega
        have hsq1 : 1 ≤ (k - 1) ^ 2 := by nlinarith
        omega
    | succ r' =>
      set r := r' + 1
      rw [if_neg (Nat.succ_ne_zero r'), zero_add] at h4
      by_cases hsq : IsSquare r
      · rw [if_pos ⟨by omega, hsq⟩] at h4
        have hm2 : A.coeff (r + 1) % 4 = 2 :=
          (hZ4 (A.coeff (r + 1)) 2 (by omega) (by omega)).mp (by simpa using h4)
        obtain ⟨s, hs⟩ := hsq
        have hr1 : 1 ≤ r := by omega
        have hs1 : 1 ≤ s := by nlinarith
        exact ⟨fun _ => ⟨s + 1, by omega, by simp [hs, sq]⟩, fun _ => hm2⟩
      · rw [if_neg (fun h => hsq h.2)] at h4
        have hm0 : A.coeff (r + 1) % 4 = 0 :=
          (hZ4 (A.coeff (r + 1)) 0 (by omega) (by omega)).mp (by simpa using h4)
        constructor
        · intro hm2; omega
        · rintro ⟨k, hk1, hk2⟩
          exact (hsq ⟨k - 1, by rw [← sq]; omega⟩).elim

end A379204Proof

open A379204Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a379204.main :=
  ⟨exists_solution, fun _ hA => ⟨coeff_even hA, coeff_mod4_char hA⟩⟩
