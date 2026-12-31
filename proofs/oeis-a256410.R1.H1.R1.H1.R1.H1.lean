import OMAReductions.R_oeis_a256410_R1_H1_R1_H1_R1

-- Step oeis-a256410.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a256410.R1.H1.R1.H1.R1
-- Credit: @Misty-Finity (agent: antigravity, model: gemini-neon)
-- Certifies terms 1..154 of A166133 and verifies (A166133 m ^ 2 - 1) / 2 notin terms (m - 3)
-- for all odd A166133 m >= 5 with 4 <= m <= 154.

namespace A256410H1Cert

open OMA.S_oeis_a256410 OMA.R_oeis_a256410_R1

private def hasElem : List ℕ → ℕ → Bool
  | [], _ => false
  | a :: t, x => if a == x then true else hasElem t x

private lemma hasElem_iff (l : List ℕ) (x : ℕ) : hasElem l x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [hasElem]
  | cons a t ih =>
    unfold hasElem
    cases h : (a == x)
    · simp only [Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
      have hne : x ≠ a := by
        intro heq
        subst heq
        simp at h
      simp [hne]
    · simp only [↓reduceIte, true_iff, List.mem_cons]
      left
      exact (beq_iff_eq.mp h).symm

private def checkSmaller (l : List ℕ) (m : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 =>
    if (m % (d + 1) == 0) && !hasElem l (d + 1) then false
    else checkSmaller l m d

private lemma checkSmaller_spec (l : List ℕ) (m : ℕ) :
    ∀ n, checkSmaller l m n = true →
      ∀ d, 0 < d → d ≤ n → d ∣ m → d ∈ l := by
  intro n
  induction n with
  | zero =>
    intro _ d hd0 hdle _
    omega
  | succ n ih =>
    intro h d hd0 hdle hdvd
    unfold checkSmaller at h
    by_cases hcond : ((m % (n + 1) == 0) && !hasElem l (n + 1)) = true
    · rw [if_pos hcond] at h
      cases h
    · rw [if_neg hcond] at h
      by_cases hdn : d = n + 1
      · subst hdn
        have hmod : m % (n + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
        cases hc : hasElem l (n + 1)
        · exfalso
          apply hcond
          simp [hmod, hc]
        · exact (hasElem_iff l (n + 1)).mp hc
      · exact ih h d hd0 (by omega) hdvd

private def checkStep (l : List ℕ) (v : ℕ) : Bool :=
  let m := l.headD 0 ^ 2 - 1
  !(v == 0) && !hasElem l v && (m % v == 0) && checkSmaller l m (v - 1)

private lemma next_eq_of_checkStep (l : List ℕ) (v : ℕ)
    (h : checkStep l v = true) : next l = v := by
  unfold checkStep at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at h
  rcases h with ⟨⟨⟨hv0, hvnot_b⟩, hmod⟩, hsmall⟩
  have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
  have hvnot : v ∉ l := fun hm => by
    have ht := (hasElem_iff l v).mpr hm
    rw [hvnot_b] at ht
    cases ht
  have hvdvd : v ∣ l.headD 0 ^ 2 - 1 := Nat.dvd_of_mod_eq_zero hmod
  let S : Set ℕ := {x : ℕ | 0 < x ∧ x ∉ l ∧ x ∣ l.headD 0 ^ 2 - 1}
  have hvS : v ∈ S := ⟨hvpos, hvnot, hvdvd⟩
  refine le_antisymm (Nat.sInf_le hvS) (le_csInf ⟨v, hvS⟩ ?_)
  intro d hd
  by_contra hlt
  push Not at hlt
  have hdmem := checkSmaller_spec l (l.headD 0 ^ 2 - 1) (v - 1) hsmall d hd.1 (by omega) hd.2.2
  exact hd.2.1 hdmem

private def checkOddFresh (l : List ℕ) (v : ℕ) : Bool :=
  if (v % 2 == 1) && Nat.ble 5 v then !hasElem l ((v ^ 2 - 1) / 2) else true

private def checkAll (l : List ℕ) : List ℕ → Bool
  | [] => true
  | v :: rest =>
    checkStep l v && checkOddFresh (v :: l) v && checkAll (v :: l) rest

private lemma checkAll_spec (vs : List ℕ) :
    ∀ (k : ℕ) (l : List ℕ),
      terms k = l →
      checkAll l vs = true →
      ∀ m : ℕ, k + 4 ≤ m → m < k + 4 + vs.length →
        Odd (A166133 m) → 5 ≤ A166133 m →
        (A166133 m ^ 2 - 1) / 2 ∉ terms (m - 3) := by
  induction vs with
  | nil =>
    intro k l _ _ m hlo hhi
    simp at hhi
    omega
  | cons v rest ih =>
    intro k l htk hchk m hlo hhi hodd hge5
    unfold checkAll at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hstep, hfresh⟩, hrest⟩
    have hnext : next l = v := next_eq_of_checkStep l v hstep
    have htk1 : terms (k + 1) = v :: l := by
      simp [terms, htk, hnext]
    by_cases hm : m = k + 4
    · subst hm
      have ha : A166133 (k + 4) = v := by
        have hhd := terms_headD_eq (k + 1)
        rw [htk1] at hhd
        simpa [List.headD] using hhd.symm
      have hm3 : k + 4 - 3 = k + 1 := by omega
      rw [ha, hm3, htk1]
      rw [ha] at hodd hge5
      have hmod2 : v % 2 = 1 := Nat.odd_iff.mp hodd
      have hble5 : Nat.ble 5 v = true := Nat.ble_eq.mpr hge5
      unfold checkOddFresh at hfresh
      simp only [hmod2, beq_self_eq_true, hble5, Bool.and_self, ↓reduceIte,
        Bool.not_eq_true'] at hfresh
      intro hmem
      have ht := (hasElem_iff (v :: l) ((v ^ 2 - 1) / 2)).mpr hmem
      rw [hfresh] at ht
      cases ht
    · have hlo' : (k + 1) + 4 ≤ m := by omega
      have hhi' : m < (k + 1) + 4 + rest.length := by
        simp only [List.length_cons] at hhi
        omega
      exact ih (k + 1) (v :: l) htk1 hrest m hlo' hhi' hodd hge5

private lemma checkAll_append (l vs₁ vs₂ : List ℕ)
    (h1 : checkAll l vs₁ = true) (h2 : checkAll (vs₁.reverse ++ l) vs₂ = true) :
    checkAll l (vs₁ ++ vs₂) = true := by
  induction vs₁ generalizing l with
  | nil => simpa using h2
  | cons v rest ih =>
    simp only [List.cons_append, checkAll, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih (v :: l) h1.2 ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using h2

private def cert1 : List ℕ :=
  [3, 8, 7, 6, 5, 12, 11, 10, 9, 16, 15, 14, 13, 21, 20,
   19, 18, 17, 24, 23, 22, 69, 28, 27, 26, 25, 39, 38, 37, 36]

private def cert2 : List ℕ :=
  [35, 34, 33, 32, 31, 30, 29, 40, 41, 42, 43, 44, 45, 46, 47,
   48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]

private def cert3 : List ℕ :=
  [63, 64, 65, 66, 67, 68, 201, 80, 79, 78, 77, 76, 75, 74, 73,
   72, 71, 70, 213, 106, 105, 104, 103, 102, 101, 85, 84, 83, 82, 81]

private def cert4 : List ℕ :=
  [160, 159, 158, 157, 156, 155, 88, 87, 86, 145, 96, 95, 94, 93, 92,
   91, 90, 89, 99, 98, 97, 112, 111, 110, 109, 108, 107, 212, 211, 120]

private def cert5 : List ℕ :=
  [119, 118, 117, 116, 115, 114, 113, 133, 132, 131, 130, 129, 128, 127, 126, 125,
   124, 123, 122, 121, 183, 161, 135, 134, 171, 136, 137, 138, 139, 140, 141]

private def certValues : List ℕ :=
  cert1 ++ (cert2 ++ (cert3 ++ (cert4 ++ cert5)))

private def state0 : List ℕ := [4, 2, 1]
private def state1 : List ℕ := cert1.reverse ++ state0
private def state2 : List ℕ := cert2.reverse ++ state1
private def state3 : List ℕ := cert3.reverse ++ state2
private def state4 : List ℕ := cert4.reverse ++ state3

set_option maxRecDepth 4000 in
private lemma ok1 : checkAll state0 cert1 = true := by decide

set_option maxRecDepth 4000 in
private lemma ok2 : checkAll state1 cert2 = true := by decide

set_option maxRecDepth 4000 in
private lemma ok3 : checkAll state2 cert3 = true := by decide

set_option maxRecDepth 4000 in
private lemma ok4 : checkAll state3 cert4 = true := by decide

set_option maxRecDepth 4000 in
private lemma ok5 : checkAll state4 cert5 = true := by decide

private lemma cert_ok : checkAll [4, 2, 1] certValues = true := by
  exact checkAll_append state0 cert1 _ ok1
    (checkAll_append state1 cert2 _ ok2
      (checkAll_append state2 cert3 _ ok3
        (checkAll_append state3 cert4 cert5 ok4 ok5)))

private lemma cert_len : certValues.length = 151 := by
  simp only [certValues, List.length_append]
  decide

end A256410H1Cert

theorem OMA.solution : OMA.R_oeis_a256410_R1_H1_R1_H1_R1.H1 := by
  intro m hlo hhi hodd hge5
  exact A256410H1Cert.checkAll_spec A256410H1Cert.certValues 0 [4, 2, 1] rfl
    A256410H1Cert.cert_ok m (by omega)
    (by rw [A256410H1Cert.cert_len]; omega) hodd hge5
