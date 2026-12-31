import OMAReductions.R_oeis_a253897_R1_H2_R1_H1_R1
import Mathlib

/-!
Certifies `OMA.R_oeis_a253897_R1_H2_R1_H1_R1.H1`: for every `n ≤ 300` with `p = n + 52` prime and `p % 4 = 1`,
starting from any permutation of `1, ..., n + 50`, the greedy A127644 / A253897 step returns
to a full permutation of `1, ..., n + k + 50` in `k > 0` steps.

All divisibility checks `(s + m) ∣ (N ! * added.prod * m)` are performed modulo `s + m` via
`prodModRange` and `prodModList` to avoid large factorials in the kernel.
-/

open OMA.S_oeis_a253897 OMA.R_oeis_a253897_R1

private noncomputable def step (l : List ℕ) : List ℕ := l ++ [next l]

private lemma sum_range'_one : ∀ N : ℕ, (List.range' 1 N).sum = N * (N + 1) / 2
  | 0 => rfl
  | N + 1 => by
    rw [List.range'_concat, List.sum_append, List.sum_singleton, sum_range'_one N]
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self N
    have h1 : N * (N + 1) / 2 = t := by omega
    have h2 : (N + 1) * (N + 1 + 1) = 2 * (t + N + 1) := by
      have : (N + 1) * (N + 1 + 1) = N * (N + 1) + 2 * (N + 1) := by ring
      omega
    rw [h2]; omega

private lemma prod_range'_one : ∀ N : ℕ, (List.range' 1 N).prod = Nat.factorial N
  | 0 => rfl
  | N + 1 => by
    rw [List.range'_concat, List.prod_append, List.prod_singleton, prod_range'_one N,
      Nat.factorial_succ]
    ring

private def prodModRange : ℕ → ℕ → ℕ → ℕ
  | 0, acc, d => acc % d
  | k + 1, acc, d =>
    if acc == 0 then 0 else prodModRange k ((acc * (k + 1)) % d) d

private theorem prodModRange_eq : ∀ (k acc d : ℕ),
    prodModRange k acc d = (acc * Nat.factorial k) % d
  | 0, acc, d => by simp [prodModRange]
  | k + 1, acc, d => by
    simp only [prodModRange]
    split_ifs with h0
    · have ha : acc = 0 := beq_iff_eq.mp h0
      simp [ha]
    · rw [prodModRange_eq k ((acc * (k + 1)) % d) d, Nat.factorial_succ]
      have h1 : (acc * (k + 1)) % d ≡ acc * (k + 1) [MOD d] := Nat.mod_modEq _ _
      have h2 := h1.mul_right (Nat.factorial k)
      change ((acc * (k + 1)) % d * Nat.factorial k) % d =
        (acc * (k + 1) * Nat.factorial k) % d at h2
      rw [h2]
      congr 1
      ring

private def prodModList : List ℕ → ℕ → ℕ → ℕ
  | [], acc, d => acc % d
  | x :: xs, acc, d =>
    if acc == 0 then 0 else prodModList xs ((acc * x) % d) d

private theorem prodModList_eq : ∀ (xs : List ℕ) (acc d : ℕ),
    prodModList xs acc d = (acc * xs.prod) % d
  | [], acc, d => by simp [prodModList]
  | x :: xs, acc, d => by
    simp only [prodModList]
    split_ifs with h0
    · have ha : acc = 0 := beq_iff_eq.mp h0
      simp [ha]
    · rw [prodModList_eq xs ((acc * x) % d) d, List.prod_cons]
      have h1 : (acc * x) % d ≡ acc * x [MOD d] := Nat.mod_modEq _ _
      have h2 := h1.mul_right xs.prod
      change ((acc * x) % d * xs.prod) % d = (acc * x * xs.prod) % d at h2
      rw [h2]
      congr 1
      ring

private def divCheck (N s : ℕ) (added : List ℕ) (m : ℕ) : Bool :=
  let d := s + m
  (prodModList added (prodModRange N 1 d) d * m) % d == 0

private theorem divCheck_iff (N s : ℕ) (added : List ℕ) (m : ℕ) :
    divCheck N s added m = true ↔ (s + m) ∣ (Nat.factorial N * added.prod * m) := by
  simp only [divCheck, beq_iff_eq]
  rw [prodModRange_eq, one_mul, prodModList_eq]
  have h1 : Nat.factorial N % (s + m) ≡ Nat.factorial N [MOD (s + m)] := Nat.mod_modEq _ _
  have h2 : (Nat.factorial N % (s + m) * added.prod) % (s + m) ≡
      Nat.factorial N * added.prod [MOD (s + m)] :=
    (Nat.mod_modEq _ _).trans (h1.mul_right added.prod)
  have h3 := h2.mul_right m
  change ((Nat.factorial N % (s + m) * added.prod) % (s + m) * m) % (s + m) =
    (Nat.factorial N * added.prod * m) % (s + m) at h3
  rw [h3]
  exact ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩

private def noSmallerAux (N s : ℕ) (added : List ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | j, fuel + 1 =>
    (added.elem j || !(divCheck N s added j)) && noSmallerAux N s added (j + 1) fuel

private theorem noSmallerAux_sound (N s : ℕ) (added : List ℕ) :
    ∀ (j fuel x : ℕ), noSmallerAux N s added j fuel = true →
      j ≤ x → x < j + fuel →
      x ∈ added ∨ ¬ (s + x) ∣ (Nat.factorial N * added.prod * x)
  | _, 0, _, _, h1, h2 => by omega
  | j, fuel + 1, x, h, h1, h2 => by
    simp only [noSmallerAux, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · rcases h.1 with hm | hd
      · exact Or.inl (List.elem_iff.mp hm)
      · exact Or.inr (fun hdvd => by
          have := (divCheck_iff N s added j).mpr hdvd
          rw [this] at hd
          cases hd)
    · exact noSmallerAux_sound N s added (j + 1) fuel x h.2 (by omega) (by omega)

private theorem next_eq_of_check {N s m : ℕ} {l added : List ℕ}
    (hperm : l.Perm (List.range' 1 N ++ added))
    (hs : s = N * (N + 1) / 2 + added.sum)
    (hgt : N < m)
    (hnotmem : added.elem m = false)
    (hdiv : divCheck N s added m = true)
    (hmin : noSmallerAux N s added (N + 1) (m - (N + 1)) = true) :
    next l = m := by
  have hsum : l.sum = s := by
    rw [hperm.sum_eq, List.sum_append, sum_range'_one, hs]
  have hprod : l.prod = Nat.factorial N * added.prod := by
    rw [hperm.prod_eq, List.prod_append, prod_range'_one]
  have hm_notin : m ∉ l := by
    rw [hperm.mem_iff, List.mem_append, List.mem_range']
    rintro (⟨i, hi, rfl⟩ | hm)
    · omega
    · have := List.elem_iff.mpr hm
      rw [this] at hnotmem
      cases hnotmem
  have hm_mem : m ∈ ({x : ℕ | 0 < x ∧ x ∉ l ∧ (l.sum + x) ∣ (l.prod * x)} : Set ℕ) := by
    refine ⟨by omega, hm_notin, ?_⟩
    rw [hsum, hprod]
    exact (divCheck_iff N s added m).mp hdiv
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le hm_mem
  · apply le_csInf ⟨m, hm_mem⟩
    rintro x ⟨hxpos, hxnotin, hxdvd⟩
    by_contra hlt
    have hxm : x < m := Nat.lt_of_not_ge hlt
    have hxgt : N < x := by
      by_contra hle
      have hxle : x ≤ N := Nat.le_of_not_lt hle
      apply hxnotin
      rw [hperm.mem_iff, List.mem_append, List.mem_range']
      exact Or.inl ⟨x - 1, by omega, by omega⟩
    rcases noSmallerAux_sound N s added (N + 1) (m - (N + 1)) x hmin (by omega) (by omega) with
      hxa | hndvd
    · apply hxnotin
      rw [hperm.mem_iff, List.mem_append]
      exact Or.inr hxa
    · rw [hsum, hprod] at hxdvd
      exact hndvd hxdvd

private def checkSeqAux (N s : ℕ) (added : List ℕ) : List ℕ → Bool
  | [] => true
  | m :: rest =>
    decide (N < m) && !(added.elem m) && divCheck N s added m &&
    noSmallerAux N s added (N + 1) (m - (N + 1)) &&
    checkSeqAux N (s + m) (added ++ [m]) rest

private theorem checkSeqAux_sound (N : ℕ) :
    ∀ (seq : List ℕ) (s : ℕ) (l added : List ℕ),
      l.Perm (List.range' 1 N ++ added) →
      s = N * (N + 1) / 2 + added.sum →
      checkSeqAux N s added seq = true →
      (step^[seq.length] l).Perm (List.range' 1 N ++ (added ++ seq))
  | [], s, l, added, hperm, _, _ => by
    simpa [List.append_nil] using hperm
  | m :: rest, s, l, added, hperm, hs, hchk => by
    simp only [checkSeqAux, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
    rcases hchk with ⟨⟨⟨⟨hgt, hnm⟩, hdiv⟩, hmin⟩, hrest⟩
    have hnext : next l = m := next_eq_of_check hperm hs hgt hnm hdiv hmin
    have hstep : (step l).Perm (List.range' 1 N ++ (added ++ [m])) := by
      unfold step
      rw [hnext, ← List.append_assoc]
      exact hperm.append_right [m]
    have hs' : s + m = N * (N + 1) / 2 + (added ++ [m]).sum := by
      rw [List.sum_append, List.sum_singleton, hs]
      omega
    have ih := checkSeqAux_sound N rest (s + m) (step l) (added ++ [m]) hstep hs' hrest
    simpa only [List.length_cons, Function.iterate_succ_apply, List.append_assoc,
      List.singleton_append] using ih

private def isNodup : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && isNodup xs

private theorem isNodup_sound : ∀ (xs : List ℕ), isNodup xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [isNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hx => ?_, isNodup_sound xs h.2⟩
    have := List.elem_iff.mpr hx
    rw [this] at h
    cases h.1

private def checkPermRange (lo : ℕ) (seq : List ℕ) : Bool :=
  let k := seq.length
  decide (0 < k) && isNodup seq &&
  seq.all (fun x => decide (lo ≤ x && x < lo + k)) &&
  (List.range' lo k).all (fun x => seq.elem x)

private theorem checkPermRange_sound {lo : ℕ} {seq : List ℕ}
    (h : checkPermRange lo seq = true) :
    0 < seq.length ∧ seq.Perm (List.range' lo seq.length) := by
  simp only [checkPermRange, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hpos, hnd⟩, hsub⟩, hsup⟩
  refine ⟨hpos, (List.perm_ext_iff_of_nodup (isNodup_sound seq hnd) List.nodup_range').mpr ?_⟩
  intro x
  constructor
  · intro hx
    have hb := hsub x hx
    rw [List.mem_range']
    exact ⟨x - lo, by omega, by omega⟩
  · intro hx
    exact List.elem_iff.mp (hsup x hx)

private def checkCase (N : ℕ) (seq : List ℕ) : Bool :=
  checkPermRange (N + 1) seq && checkSeqAux N (N * (N + 1) / 2) [] seq

private theorem checkCase_sound {N : ℕ} {seq : List ℕ} {l : List ℕ}
    (hperm : l.Perm (List.range' 1 N))
    (hchk : checkCase N seq = true) :
    ∃ k : ℕ, 0 < k ∧ (step^[k] l).Perm (List.range' 1 (N + k)) := by
  simp only [checkCase, Bool.and_eq_true] at hchk
  obtain ⟨hpos, hseqPerm⟩ := checkPermRange_sound hchk.1
  have h0 : l.Perm (List.range' 1 N ++ []) := by simpa using hperm
  have hs0 : N * (N + 1) / 2 = N * (N + 1) / 2 + ([] : List ℕ).sum := by simp
  have hres := checkSeqAux_sound N seq (N * (N + 1) / 2) l [] h0 hs0 hchk.2
  simp only [List.nil_append] at hres
  refine ⟨seq.length, hpos, hres.trans ?_⟩
  have happ := List.Perm.append_left (List.range' 1 N) hseqPerm
  have hr : List.range' 1 N ++ List.range' (N + 1) seq.length = List.range' 1 (N + seq.length) := by
    have := List.range'_append (s := 1) (m := N) (n := seq.length) (step := 1)
    simpa [Nat.add_comm] using this
  rwa [hr] at happ

private def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 1) fuel

private def isPrimeFuel (fuel n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivFrom n 2 fuel

private theorem noDivFrom_of_prime {n : ℕ} (hp : n.Prime) :
    ∀ (d fuel : ℕ), 2 ≤ d → noDivFrom n d fuel = true
  | _, 0, _ => rfl
  | d, fuel + 1, hd => by
    unfold noDivFrom
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
      rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
      · omega
      · subst h
        have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd
        omega
    · exact noDivFrom_of_prime hp (d + 1) fuel (by omega)

private theorem isPrimeFuel_of_prime {n fuel : ℕ} (hp : n.Prime) :
    isPrimeFuel fuel n = true := by
  simp only [isPrimeFuel, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDivFrom_of_prime hp 2 fuel (le_refl 2)⟩

private def caseTable : List (ℕ × List ℕ) := [
  (1, [54, 55, 53, 52]),
  (9, [63, 67, 60, 61, 69, 66, 64, 68, 62, 65]),
  (21, [76, 72, 79, 73, 84, 75, 81, 78, 74, 77, 83, 88, 92, 87, 82, 86, 90, 85, 89, 80, 91]),
  (37, [92, 95, 89, 96, 88, 98, 91, 99, 93, 101, 90, 100, 94, 97]),
  (45, [101, 96, 103, 98, 102, 99, 97, 100]),
  (49, [104, 105, 106, 100, 102, 101, 108, 109, 103, 107]),
  (57, [109, 108]),
  (61, [120, 112, 113, 114, 115, 119, 121, 124, 118, 123, 116, 125, 134, 126, 127, 117, 122, 131, 132, 133, 129, 137, 128, 139, 140, 141, 138, 142, 130, 135, 136]),
  (85, [137, 136]),
  (97, [155, 153, 150, 148, 154, 152, 158, 151, 156, 157, 149]),
  (105, [160, 158, 159, 161, 168, 169, 156, 165, 166, 164, 170, 157, 167, 172, 162, 171, 177, 173, 163, 174, 178, 175, 181, 176, 184, 182, 187, 183, 180, 186, 185, 179]),
  (121, [174, 172, 173]),
  (129, [186, 182, 187, 183, 180, 192, 185, 184, 191, 189, 181, 188, 193, 190]),
  (141, [194, 192, 193]),
  (145, [201, 200, 199, 198, 203, 202, 206, 204, 205, 197, 196]),
  (177, [230, 233, 231, 228, 229, 232]),
  (181, [233, 232]),
  (189, [245, 247, 240, 252, 249, 242, 241, 248, 244, 253, 251, 243, 254, 255, 246, 250]),
  (205, [259, 266, 260, 256, 257, 258, 267, 263, 274, 264, 261, 262, 270, 265, 271, 272, 280, 277, 275, 276, 279, 268, 273, 285, 269, 287, 283, 281, 282, 284, 291, 289, 286, 290, 292, 288, 300, 278, 293, 294, 295, 305, 306, 301, 299, 303, 296, 309, 297, 307, 308, 313, 310, 298, 304, 314, 302, 315, 317, 311, 316, 312]),
  (217, [269, 268]),
  (225, [277, 276]),
  (229, [282, 285, 286, 281, 280, 288, 293, 289, 290, 283, 294, 291, 298, 292, 300, 284, 301, 297, 299, 307, 287, 305, 308, 295, 296, 312, 303, 302, 313, 304, 311, 314, 310, 309, 306]),
  (241, [294, 296, 292, 297, 295, 293]),
  (261, [313, 312]),
  (265, [321, 319, 320, 324, 322, 325, 328, 316, 317, 330, 333, 327, 318, 342, 323, 326, 329, 332, 341, 340, 334, 338, 336, 335, 348, 345, 343, 331, 347, 337, 350, 339, 346, 355, 351, 349, 352, 357, 360, 344, 358, 362, 365, 353, 361, 367, 354, 359, 356, 369, 372, 364, 374, 375, 366, 370, 363, 371, 373, 368]),
  (285, [339, 340, 338, 341, 336, 337]),
  (297, [354, 355, 351, 349, 348, 352, 356, 353, 350])
]

private def checkRange (lo cnt : ℕ) : Bool :=
  (List.range' lo cnt).all fun n =>
    if isPrimeFuel 25 (n + 52) && ((n + 52) % 4 == 1) then
      match caseTable.find? (fun p => p.1 == n) with
      | some (_, seq) => checkCase (n + 50) seq
      | none => false
    else true

private theorem ok0 : checkRange 0 100 = true := by decide +kernel
private theorem ok1 : checkRange 100 100 = true := by decide +kernel
private theorem ok2 : checkRange 200 101 = true := by decide +kernel

private theorem checkRange_sound {lo cnt n : ℕ} (hchk : checkRange lo cnt = true)
    (hlo : lo ≤ n) (hhi : n < lo + cnt)
    (hp : (n + 52).Prime) (hmod : (n + 52) % 4 = 1) :
    ∃ seq : List ℕ, checkCase (n + 50) seq = true := by
  simp only [checkRange, List.all_eq_true] at hchk
  have hmem : n ∈ List.range' lo cnt := by
    rw [List.mem_range']
    exact ⟨n - lo, by omega, by omega⟩
  have hn := hchk n hmem
  have hcond : (isPrimeFuel 25 (n + 52) && ((n + 52) % 4 == 1)) = true := by
    simp [isPrimeFuel_of_prime hp, hmod]
  rw [hcond] at hn
  simp only [ite_true] at hn
  cases hfind : caseTable.find? (fun p => p.1 == n) with
  | none => rw [hfind] at hn; cases hn
  | some p =>
    rw [hfind] at hn
    exact ⟨p.2, hn⟩

theorem OMA.solution : OMA.R_oeis_a253897_R1_H2_R1_H1_R1.H1 := by
  intro n hle hperm hp hmod
  have hcase : ∃ seq : List ℕ, checkCase (n + 50) seq = true := by
    by_cases h1 : n < 100
    · exact checkRange_sound ok0 (Nat.zero_le n) h1 hp hmod
    · by_cases h2 : n < 200
      · exact checkRange_sound ok1 (by omega) h2 hp hmod
      · exact checkRange_sound ok2 (by omega) (by omega) hp hmod
  obtain ⟨seq, hseq⟩ := hcase
  obtain ⟨k, hkpos, hkperm⟩ := checkCase_sound hperm hseq
  refine ⟨k, hkpos, ?_⟩
  have hiter : ((fun l => l ++ [next l])^[n + k] (List.range' 1 50)) =
      step^[k] ((fun l => l ++ [next l])^[n] (List.range' 1 50)) := by
    rw [Nat.add_comm, Function.iterate_add_apply]
    rfl
  rw [hiter]
  have hadd : n + 50 + k = n + k + 50 := by omega
  rwa [hadd] at hkperm

