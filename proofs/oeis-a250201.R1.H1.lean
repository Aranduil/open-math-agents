import OMAReductions.R_oeis_a250201_R1
import Mathlib

/-!
# Proof of `oeis-a250201.R1.H1`

For every `2 ≤ n ≤ 100`, we exhibit an explicit integer `b ≥ 2` such that
`homCyclotomic n b (b - 1)` is a prime integer.

The proof consists of three kernel-verified components:
1. **Homogeneous cyclotomic evaluation via divisor products**: using
   `∏ d ∈ n.divisors, cyclotomic d ℤ = X ^ n - 1`, we prove that
   `∏ d ∈ n.divisors, homCyclotomic d b (b - 1) = b ^ n - (b - 1) ^ n` for all
   `n ≥ 1` and `b ≥ 2`. This allows verifying `homCyclotomic n b (b - 1) = P`
   directly from a short verified divisor-value table by exact integer multiplication.
2. **Kernel-checked primality certificates**: we formalize small trial division
   (`N < 10000`), Pocklington `N - 1` (both quadratic `F ^ 2 > N` and cubic
   Brillhart–Lehmer–Selfridge `F ^ 3 > N`), generalized Morrison `N + 1` in the
   quadratic ring `(ZMod p)[√d]` (both quadratic and cubic), and combined
   `N - 1` / `N + 1` CRT certificates (`lcm(F₁, F₂) ^ 2 > N`). Modular
   exponentiations are verified by base-256 pure `Nat` arithmetic (`powMod256`)
   and 16-bit checkpointed quadratic arithmetic (`checkQPow`), with explicit
   modular inverses avoiding `Nat.gcd` inside the kernel.
3. **Finite case split over `2 ≤ n ≤ 100`**: a topologically ordered DAG of
   verified prime certificates and 99 witness theorems closes `OMA.solution`.
-/

namespace A250201H1Proof
-- Pr denotes Nat.Prime. pc2 and pc3 use the square and cube bounds.
-- ltB lifts a Boolean comparison. acP and aoP build the proofs for lists.

open Polynomial

lemma nbeq_true {a b : ℕ} : Nat.beq a b = true ↔ a = b := by
  rw [Nat.beq_eq]
lemma nbeq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, nbeq_true]
lemma nblt_true {a b : ℕ} : Nat.blt a b = true ↔ a < b := by
  rw [Nat.blt_eq]
lemma nblt_false {a b : ℕ} : Nat.blt a b = false ↔ ¬ a < b := by
  rw [← Bool.not_eq_true, nblt_true]

-- ### 1. Homogeneous cyclotomic product identity and divisor-table verifier

def evalHom (P : ℤ[X]) (x y : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i * y ^ (P.natDegree - i)

lemma evalHom_cast_rat (P : ℤ[X]) (x y : ℤ) (hy : (y : ℚ) ≠ 0) :
    (evalHom P x y : ℚ) = (y : ℚ) ^ P.natDegree * Polynomial.aeval ((x : ℚ) / (y : ℚ)) P := by
  unfold evalHom
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsplit : (y : ℚ) ^ P.natDegree = (y : ℚ) ^ i * (y : ℚ) ^ (P.natDegree - i) := by
    rw [← pow_add, add_tsub_cancel_of_le hle]
  rw [div_pow, hsplit]
  have hyi : (y : ℚ) ^ i ≠ 0 := pow_ne_zero i hy
  simp only [eq_intCast]
  field_simp [hyi]

lemma evalHom_mul {P Q : ℤ[X]} (hP : P.Monic) (hQ : Q.Monic) {x y : ℤ} (hy : y ≠ 0) :
    evalHom (P * Q) x y = evalHom P x y * evalHom Q x y := by
  have hyq : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, evalHom_cast_rat _ _ _ hyq, evalHom_cast_rat _ _ _ hyq,
    evalHom_cast_rat _ _ _ hyq, map_mul, hP.natDegree_mul hQ, pow_add]
  ring

lemma evalHom_prod {s : Finset ℕ} {f : ℕ → ℤ[X]}
    (hf : ∀ d ∈ s, (f d).Monic) {x y : ℤ} (hy : y ≠ 0) :
    evalHom (∏ d ∈ s, f d) x y = ∏ d ∈ s, evalHom (f d) x y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [evalHom]
  | insert a s ha ih =>
    have hfa : (f a).Monic := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ d ∈ s, (f d).Monic := fun d hd => hf d (Finset.mem_insert_of_mem hd)
    have hprod : (∏ d ∈ s, f d).Monic := Polynomial.monic_prod_of_monic s f hfs
    rw [Finset.prod_insert ha, Finset.prod_insert ha, evalHom_mul hfa hprod hy, ih hfs]

lemma evalHom_X_pow_sub_one {n : ℕ} (hn : 1 ≤ n) {x y : ℤ} (hy : y ≠ 0) :
    evalHom (X ^ n - 1 : ℤ[X]) x y = x ^ n - y ^ n := by
  have hn0 : n ≠ 0 := by omega
  have hyq : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  apply Int.cast_injective (α := ℚ)
  rw [evalHom_cast_rat _ _ _ hyq]
  have hdeg : (X ^ n - 1 : ℤ[X]).natDegree = n := by
    have := Polynomial.natDegree_X_pow_sub_C (n := n) (r := (1 : ℤ))
    simpa [hn0] using this
  rw [hdeg, map_sub, map_pow, aeval_X, map_one, div_pow]
  have hyn : (y : ℚ) ^ n ≠ 0 := pow_ne_zero n hyq
  push_cast
  field_simp [hyn]

lemma prod_homCyclotomic_eq {n : ℕ} (hn : 1 ≤ n) {b : ℕ} (hb : 2 ≤ b) :
    ∏ d ∈ n.divisors, OMA.S_oeis_a250201.homCyclotomic d (b : ℤ) ((b - 1 : ℕ) : ℤ) =
      (b : ℤ) ^ n - ((b - 1 : ℕ) : ℤ) ^ n := by
  have hy : ((b - 1 : ℕ) : ℤ) ≠ 0 := by omega
  have hmon : ∀ d ∈ n.divisors, (Polynomial.cyclotomic d ℤ).Monic :=
    fun d _ => Polynomial.cyclotomic.monic d ℤ
  have hprod : ∏ d ∈ n.divisors, Polynomial.cyclotomic d ℤ = X ^ n - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega) ℤ
  have hev : ∀ d, OMA.S_oeis_a250201.homCyclotomic d (b : ℤ) ((b - 1 : ℕ) : ℤ) =
      evalHom (Polynomial.cyclotomic d ℤ) (b : ℤ) ((b - 1 : ℕ) : ℤ) := fun _ => rfl
  simp_rw [hev]
  rw [← evalHom_prod hmon hy, hprod, evalHom_X_pow_sub_one hn hy]

def lookupVal : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (k, v) :: rest, d => if Nat.beq k d then v else lookupVal rest d

def prodDivList (tbl : List (ℕ × ℕ)) (d : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (k, v) :: rest =>
    if Nat.beq (Nat.mod d k) 0 then Nat.mul v (prodDivList tbl d rest)
    else prodDivList tbl d rest

def checkDivTbl (n b : ℕ) (tbl : List (ℕ × ℕ)) : Bool :=
  let rec hasAll : ℕ → Bool
    | 0 => true
    | k + 1 =>
      let ok := if Nat.beq (Nat.mod n (k + 1)) 0 then Nat.blt 0 (lookupVal tbl (k + 1)) else true
      ok && hasAll k
  let rec checkEq : List (ℕ × ℕ) → Bool
    | [] => true
    | (d, v) :: rest =>
      Nat.blt 0 d && Nat.blt 0 v &&
      Nat.beq (prodDivList tbl d tbl) (Nat.sub (Nat.pow b d) (Nat.pow (Nat.sub b 1) d)) &&
      checkEq rest
  let rec noDup : List (ℕ × ℕ) → ℕ → Bool
    | [], _ => true
    | (d, _) :: rest, prev => Nat.blt prev d && noDup rest d
  noDup tbl 0 && hasAll n && checkEq tbl

lemma lookupVal_mem {tbl : List (ℕ × ℕ)} {d : ℕ} (h : 0 < lookupVal tbl d) :
    (d, lookupVal tbl d) ∈ tbl := by
  induction tbl with
  | nil => simp [lookupVal] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    unfold lookupVal at h ⊢
    by_cases hkd : k = d
    · subst hkd; simp
    · have hbeq : Nat.beq k d = false := nbeq_false.mpr hkd
      rw [hbeq] at h ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact List.mem_cons_of_mem _ (ih h)

lemma checkDivTbl_noDup_strict : ∀ (tbl : List (ℕ × ℕ)) (prev : ℕ),
    checkDivTbl.noDup tbl prev = true →
    (∀ p ∈ tbl, prev < p.1) ∧ (tbl.map Prod.fst).Nodup := by
  intro tbl
  induction tbl with
  | nil => intro prev _; exact ⟨by simp, List.nodup_nil⟩
  | cons hd tl ih =>
    intro prev h
    rcases hd with ⟨d, v⟩
    unfold checkDivTbl.noDup at h
    simp only [Bool.and_eq_true, nblt_true] at h
    obtain ⟨hgt, htl⟩ := h
    obtain ⟨hall, hnd⟩ := ih d htl
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hgt
      · exact lt_trans hgt (hall p hmem)
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨p, hp, rfl⟩
      exact lt_irrefl _ (hall p hp)

lemma lookupVal_of_mem_nodup {tbl : List (ℕ × ℕ)} (hnd : (tbl.map Prod.fst).Nodup)
    {d v : ℕ} (hmem : (d, v) ∈ tbl) : lookupVal tbl d = v := by
  induction tbl with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k, w⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    unfold lookupVal
    rcases List.mem_cons.mp hmem with heq | htl
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp
    · have hne : k ≠ d := by
        intro heq; subst heq
        exact hnd.1 (List.mem_map.mpr ⟨(k, v), htl, rfl⟩)
      rw [nbeq_false.mpr hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 htl

lemma checkDivTbl_hasAll {n : ℕ} {tbl : List (ℕ × ℕ)} :
    ∀ m, checkDivTbl.hasAll n tbl m = true →
      ∀ k, 1 ≤ k → k ≤ m → k ∣ n → 0 < lookupVal tbl k := by
  intro m
  induction m with
  | zero => intro _ k hk1 hk0; omega
  | succ m ih =>
    intro h k hk1 hkm hdiv
    unfold checkDivTbl.hasAll at h
    simp only [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · have hmod : Nat.beq (Nat.mod n (m + 1)) 0 = true :=
        nbeq_true.mpr (Nat.mod_eq_zero_of_dvd hdiv)
      have h1 := h.1
      rw [hmod] at h1
      simpa [nblt_true] using h1
    · exact ih h.2 k hk1 (Nat.lt_succ_iff.mp hlt) hdiv

lemma checkDivTbl_checkEq {b : ℕ} {tbl : List (ℕ × ℕ)} :
    ∀ L, checkDivTbl.checkEq b tbl L = true →
      ∀ p ∈ L, 0 < p.1 ∧ 0 < p.2 ∧
        prodDivList tbl p.1 tbl = b ^ p.1 - (b - 1) ^ p.1 := by
  intro L
  induction L with
  | nil => intro _ p hp; cases hp
  | cons hd tl ih =>
    intro h p hp
    rcases hd with ⟨d, v⟩
    unfold checkDivTbl.checkEq at h
    simp only [Bool.and_eq_true, nblt_true, nbeq_true] at h
    rcases List.mem_cons.mp hp with rfl | htl
    · exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
    · exact ih h.2 p htl

lemma prodDivList_eq_finset_prod {tbl : List (ℕ × ℕ)} (hnd : (tbl.map Prod.fst).Nodup)
    (hpos : ∀ p ∈ tbl, 0 < p.1) (d : ℕ) (hd_pos : 0 < d)
    (hcov : ∀ k, k ∣ d → 0 < lookupVal tbl k) :
    prodDivList tbl d tbl = ∏ k ∈ d.divisors, lookupVal tbl k := by
  have hgen : ∀ L : List (ℕ × ℕ), (L.map Prod.fst).Nodup →
      (∀ p ∈ L, 0 < p.1) → (∀ p ∈ L, lookupVal tbl p.1 = p.2) →
      prodDivList tbl d L = ∏ k ∈ (L.map Prod.fst).toFinset.filter (· ∣ d), lookupVal tbl k := by
    intro L
    induction L with
    | nil => intro _ _ _; simp [prodDivList]
    | cons hd tl ih =>
      intro hndL hposL hluL
      rcases hd with ⟨k, v⟩
      rw [List.map_cons, List.nodup_cons] at hndL
      have hpos_tl : ∀ p ∈ tl, 0 < p.1 := fun p hp => hposL p (List.mem_cons_of_mem _ hp)
      have hlu_tl : ∀ p ∈ tl, lookupVal tbl p.1 = p.2 := fun p hp => hluL p (List.mem_cons_of_mem _ hp)
      have hih := ih hndL.2 hpos_tl hlu_tl
      have hk_notmem : k ∉ (tl.map Prod.fst).toFinset := by
        simpa [List.mem_toFinset] using hndL.1
      unfold prodDivList
      by_cases hkd : k ∣ d
      · have hmod : Nat.beq (Nat.mod d k) 0 = true :=
          nbeq_true.mpr (Nat.mod_eq_zero_of_dvd hkd)
        rw [hmod]
        simp only [↓reduceIte, List.map_cons, List.toFinset_cons, Finset.filter_insert, hkd]
        rw [Finset.prod_insert (by simp [hk_notmem]), hluL (k, v) (List.mem_cons_self ..), ← hih]
        rfl
      · have hmod : Nat.beq (Nat.mod d k) 0 = false :=
          nbeq_false.mpr fun hz => hkd (Nat.dvd_of_mod_eq_zero hz)
        rw [hmod]
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.toFinset_cons,
          Finset.filter_insert, hkd]
        exact hih
  rw [hgen tbl hnd hpos (fun p hp => lookupVal_of_mem_nodup hnd hp)]
  congr 1
  ext k
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hkd⟩
    exact ⟨hkd, hd_pos.ne'⟩
  · rintro ⟨hkd, _⟩
    have hmem := lookupVal_mem (hcov k hkd)
    exact ⟨⟨(k, lookupVal tbl k), hmem, rfl⟩, hkd⟩

lemma homCyclotomic_eq_of_checkDivTbl {n b : ℕ} (hn : 1 ≤ n) (hb : 2 ≤ b)
    {tbl : List (ℕ × ℕ)} (hchk : checkDivTbl n b tbl = true) :
    OMA.S_oeis_a250201.homCyclotomic n (b : ℤ) ((b - 1 : ℕ) : ℤ) = (lookupVal tbl n : ℤ) := by
  unfold checkDivTbl at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hnd0, hall⟩, heq⟩ := hchk
  obtain ⟨hpos_tbl, hnd⟩ := checkDivTbl_noDup_strict tbl 0 hnd0
  have hcov_n : ∀ k, k ∣ n → 0 < lookupVal tbl k := by
    intro k hkn
    have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hkn (by omega)
    have hkn_le : k ≤ n := Nat.le_of_dvd (by omega) hkn
    exact checkDivTbl_hasAll n hall k hk1 hkn_le hkn
  have hmain : ∀ d, d ∣ n →
      OMA.S_oeis_a250201.homCyclotomic d (b : ℤ) ((b - 1 : ℕ) : ℤ) = (lookupVal tbl d : ℤ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hdn
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hcov_d : ∀ k, k ∣ d → 0 < lookupVal tbl k := fun k hkd => hcov_n k (dvd_trans hkd hdn)
      have hd_mem : (d, lookupVal tbl d) ∈ tbl := lookupVal_mem (hcov_n d hdn)
      have hprod_nat : ∏ k ∈ d.divisors, lookupVal tbl k = b ^ d - (b - 1) ^ d := by
        rw [← prodDivList_eq_finset_prod hnd hpos_tbl d hd_pos hcov_d]
        exact (checkDivTbl_checkEq tbl heq (d, lookupVal tbl d) hd_mem).2.2
      have hle_pow : (b - 1) ^ d ≤ b ^ d := Nat.pow_le_pow_left (Nat.sub_le b 1) d
      have hprod_int : (∏ k ∈ d.divisors, (lookupVal tbl k : ℤ)) =
          (b : ℤ) ^ d - ((b - 1 : ℕ) : ℤ) ^ d := by
        rw [← Nat.cast_prod, hprod_nat, Nat.cast_sub hle_pow, Nat.cast_pow, Nat.cast_pow]
      have hcyc_prod := prod_homCyclotomic_eq hd_pos hb
      have hsplit : d.divisors = insert d d.properDivisors := by
        ext k
        simp only [Nat.mem_divisors, Finset.mem_insert, Nat.mem_properDivisors]
        constructor
        · rintro ⟨hkd, _⟩
          rcases Nat.eq_or_lt_of_le (Nat.le_of_dvd hd_pos hkd) with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hkd, hlt⟩
        · rintro (rfl | ⟨hkd, _⟩)
          · exact ⟨dvd_rfl, hd_pos.ne'⟩
          · exact ⟨hkd, hd_pos.ne'⟩
      have hd_not_prop : d ∉ d.properDivisors := by simp [Nat.mem_properDivisors]
      rw [hsplit, Finset.prod_insert hd_not_prop] at hcyc_prod hprod_int
      have hprop_eq : ∏ k ∈ d.properDivisors,
            OMA.S_oeis_a250201.homCyclotomic k (b : ℤ) ((b - 1 : ℕ) : ℤ) =
          ∏ k ∈ d.properDivisors, (lookupVal tbl k : ℤ) := by
        apply Finset.prod_congr rfl
        intro k hk
        rw [Nat.mem_properDivisors] at hk
        exact ih k hk.2 (dvd_trans hk.1 hdn)
      rw [hprop_eq] at hcyc_prod
      have hprop_ne : (∏ k ∈ d.properDivisors, (lookupVal tbl k : ℤ)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro k hk
        rw [Nat.mem_properDivisors] at hk
        exact Int.ofNat_ne_zero.mpr (hcov_d k hk.1).ne'
      exact mul_right_cancel₀ hprop_ne (hcyc_prod.trans hprod_int.symm)
  exact hmain n dvd_rfl

-- ### 2. Small trial-division primality (`N < 10000`)

def trialOdd (N : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if Nat.blt N (Nat.mul d d) then true
    else if Nat.beq (Nat.mod N d) 0 then false
    else trialOdd N fuel (Nat.add d 2)

def isSmallPrime (N : ℕ) : Bool :=
  if Nat.beq N 2 then true
  else if Nat.blt N 2 then false
  else if Nat.beq (Nat.mod N 2) 0 then false
  else trialOdd N 60 3

lemma trialOdd_spec (N : ℕ) : ∀ fuel d,
    Odd d → 3 ≤ d → trialOdd N fuel d = true →
    ∀ k, d ≤ k → k * k ≤ N → Odd k → ¬ k ∣ N := by
  intro fuel
  induction fuel with
  | zero => intro d _ _ h; simp [trialOdd] at h
  | succ fuel ih =>
    intro d hodd hd3 h k hdk hkN hkodd hkdvd
    unfold trialOdd at h
    by_cases hstop : N < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · have hb1 : Nat.blt N (Nat.mul d d) = false := nblt_false.mpr hstop
      rw [hb1] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hd0 : Nat.mod N d = 0
      · have hb2 : Nat.beq (Nat.mod N d) 0 = true := nbeq_true.mpr hd0
        rw [hb2] at h; simp at h
      · have hb2 : Nat.beq (Nat.mod N d) 0 = false := nbeq_false.mpr hd0
        rw [hb2] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases Nat.eq_or_lt_of_le hdk with rfl | hlt
        · exact hd0 (Nat.mod_eq_zero_of_dvd hkdvd)
        · have hstep : d + 2 ≤ k := by
            rcases hodd with ⟨a, rfl⟩
            rcases hkodd with ⟨b, rfl⟩
            omega
          exact ih (d + 2) (by rcases hodd with ⟨a, rfl⟩; exact ⟨a + 1, by ring⟩)
            (by omega) h k hstep hkN hkodd hkdvd

lemma smP {N : ℕ} (h : isSmallPrime N = true) : Nat.Prime N := by
  unfold isSmallPrime at h
  by_cases h2 : N = 2
  · subst h2; exact Nat.prime_two
  · rw [nbeq_false.mpr h2] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hlt2 : N < 2
    · have : Nat.blt N 2 = true := nblt_true.mpr hlt2
      rw [this] at h; simp at h
    · have hb1 : Nat.blt N 2 = false := nblt_false.mpr hlt2
      rw [hb1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases heven : N % 2 = 0
      · have : Nat.beq (Nat.mod N 2) 0 = true := nbeq_true.mpr heven
        rw [this] at h; simp at h
      · have hb2 : Nat.beq (Nat.mod N 2) 0 = false := nbeq_false.mpr heven
        rw [hb2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [Nat.prime_def_lt']
        refine ⟨by omega, fun k hk2 hklt hkdiv => ?_⟩
        -- Use minFac of N, which is ≤ √N!
        have hmin_prime : Nat.Prime N.minFac := Nat.minFac_prime (by omega)
        have hmin_dvd : N.minFac ∣ N := Nat.minFac_dvd N
        have hmin_sq : N.minFac * N.minFac ≤ N := by
          have hcomp : ¬ Nat.Prime N := fun hp => by
            rcases hp.eq_one_or_self_of_dvd k hkdiv with rfl | rfl <;> omega
          have := Nat.minFac_sq_le_self (by omega) hcomp
          simpa [sq] using this
        have hmin_ne2 : N.minFac ≠ 2 := by
          intro hm2; rw [hm2] at hmin_dvd; exact heven (Nat.mod_eq_zero_of_dvd hmin_dvd)
        have hmin_odd : Odd N.minFac := hmin_prime.odd_of_ne_two hmin_ne2
        have hmin_ge3 : 3 ≤ N.minFac := by have := hmin_prime.two_le; omega
        exact trialOdd_spec N 60 3 ⟨1, rfl⟩ le_rfl h N.minFac hmin_ge3 hmin_sq hmin_odd hmin_dvd

-- ### 3. Base-256 pure `Nat` modular exponentiation and Pocklington `N - 1`

def powMod256 (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => Nat.mod 1 m
  | fuel + 1, e =>
    Nat.mod (Nat.mul (Nat.pow (powMod256 m a fuel (Nat.div e 256)) 256) (Nat.pow a (Nat.mod e 256))) m

def div256Zero : ℕ → ℕ → Bool
  | 0, e => Nat.beq e 0
  | fuel + 1, e => div256Zero fuel (Nat.div e 256)

lemma powMod256_zmod {m p a : ℕ} (hp : p ∣ m) (hm : 1 < m) :
    ∀ fuel e, div256Zero fuel e = true →
      ((powMod256 m a fuel e : ℕ) : ZMod p) = (a : ZMod p) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    unfold div256Zero at he
    have he0 : e = 0 := nbeq_true.mp he
    subst he0
    unfold powMod256
    change ((1 % m : ℕ) : ZMod p) = (a : ZMod p) ^ 0
    rw [Nat.mod_eq_of_lt hm]
    simp
  | succ fuel ih =>
    intro e he
    unfold div256Zero at he
    have hih := ih (e / 256) he
    unfold powMod256
    have hmod_cast : ∀ x : ℕ, ((Nat.mod x m : ℕ) : ZMod p) = (x : ZMod p) := fun x => by
      have h1 : x % m + m * (x / m) = x := Nat.mod_add_div x m
      have h2 : ((x % m + m * (x / m) : ℕ) : ZMod p) = (x : ZMod p) := by rw [h1]
      rw [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff m p).mpr hp, zero_mul, add_zero] at h2
      exact h2
    rw [hmod_cast]
    change (((powMod256 m a fuel (e / 256)) ^ 256 * a ^ (e % 256) : ℕ) : ZMod p) = (a : ZMod p) ^ e
    push_cast
    rw [hih, ← pow_mul, ← pow_add, mul_comm, Nat.div_add_mod e 256]

lemma coprime_of_mul_mod_one {x inv m p : ℕ} (hp_prime : Nat.Prime p) (hpm : p ∣ m)
    (hmul : (x * inv) % m = 1) : ¬ p ∣ x := by
  intro hpx
  have h1 : p ∣ (x * inv) % m := by
    have hdiv : p ∣ x * inv := dvd_mul_of_dvd_left hpx inv
    have hmod := Nat.dvd_sub (hdiv) (dvd_mul_of_dvd_left hpm (x * inv / m))
    rwa [← Nat.mod_eq_sub_mul_div] at hmod
  rw [hmul] at h1
  exact hp_prime.not_dvd_one h1

-- Pocklington factor witness: `(q, e, a, inv)` where `inv` is inverse of `a^((N-1)/q) + N - 1 mod N`
def checkPockList (N fuel : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, accF => Nat.beq (Nat.mod (Nat.sub N 1) accF) 0
  | (q, e, a, inv) :: rest, prevQ, accF =>
    Nat.blt prevQ q && Nat.blt 0 e &&
    Nat.beq (powMod256 N a fuel (Nat.sub N 1)) 1 &&
    let x := powMod256 N a fuel (Nat.div (Nat.sub N 1) q)
    Nat.beq (Nat.mod (Nat.mul (Nat.sub (Nat.add x N) 1) inv) N) 1 &&
    checkPockList N fuel rest q (Nat.mul accF (Nat.pow q e))

def prodFList : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (q, e, _, _) :: rest, acc => prodFList rest (Nat.mul acc (Nat.pow q e))

lemma pock_prime_power_dvd {N p q e a inv fuel : ℕ}
    (hN1 : 1 < N) (hp_prime : Nat.Prime p) (hpN : p ∣ N)
    (hq_prime : Nat.Prime q) (_he_pos : 0 < e) (hqe_dvd : q ^ e ∣ N - 1)
    (hfuel : div256Zero fuel (N - 1) = true)
    (hf1 : powMod256 N a fuel (N - 1) = 1)
    (hinv : ((powMod256 N a fuel ((N - 1) / q) + N - 1) * inv) % N = 1) :
    q ^ e ∣ p - 1 := by
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hfuel_q : div256Zero fuel ((N - 1) / q) = true := by
    have hmono : ∀ f x y, x ≤ y → div256Zero f y = true → div256Zero f x = true := by
      intro f
      induction f with
      | zero =>
        intro x y hxy hy
        unfold div256Zero at hy ⊢
        have hy0 : y = 0 := nbeq_true.mp hy
        exact nbeq_true.mpr (by omega)
      | succ f ih =>
        intro x y hxy hy
        exact ih (x / 256) (y / 256) (Nat.div_le_div_right hxy) hy
    exact hmono fuel _ _ (Nat.div_le_self _ _) hfuel
  have ha_pow : (a : ZMod p) ^ (N - 1) = 1 := by
    rw [← powMod256_zmod hpN hN1 fuel (N - 1) hfuel, hf1]; simp
  have ha_ne0 : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at ha_pow
    exact zero_ne_one ha_pow
  have ha_q_ne1 : (a : ZMod p) ^ ((N - 1) / q) ≠ 1 := by
    intro h1
    rw [← powMod256_zmod hpN hN1 fuel ((N - 1) / q) hfuel_q] at h1
    set x := powMod256 N a fuel ((N - 1) / q)
    have hdiv_x : p ∣ x + N - 1 := by
      have hcast : ((x + N - 1 : ℕ) : ZMod p) = 0 := by
        have hle : 1 ≤ x + N := by omega
        rw [Nat.cast_sub hle, Nat.cast_add, h1, (ZMod.natCast_eq_zero_iff N p).mpr hpN]
        ring
      exact (ZMod.natCast_eq_zero_iff (x + N - 1) p).mp hcast
    exact coprime_of_mul_mod_one hp_prime hpN hinv hdiv_x
  have hord_dvd_N1 : orderOf (a : ZMod p) ∣ N - 1 := orderOf_dvd_of_pow_eq_one ha_pow
  have hord_ndvd : ¬ orderOf (a : ZMod p) ∣ (N - 1) / q := fun h =>
    ha_q_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hord_dvd_p1 : orderOf (a : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
  have hqe_dvd_ord : q ^ e ∣ orderOf (a : ZMod p) := by
    rcases hord_dvd_N1 with ⟨k, hk⟩
    have hq_ndvd_k : ¬ q ∣ k := by
      intro hqk
      rcases hqk with ⟨m, rfl⟩
      apply hord_ndvd
      refine ⟨m, ?_⟩
      have hq_pos : 0 < q := hq_prime.pos
      have : (orderOf (a : ZMod p) * (q * m)) / q = orderOf (a : ZMod p) * m := by
        rw [show orderOf (a : ZMod p) * (q * m) = (orderOf (a : ZMod p) * m) * q by ring,
          Nat.mul_div_cancel _ hq_pos]
      rw [hk, this]
    have hcop : Nat.Coprime (q ^ e) k := (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_k).pow_left e
    rw [hk] at hqe_dvd
    exact hcop.dvd_of_dvd_mul_right hqe_dvd
  exact dvd_trans hqe_dvd_ord hord_dvd_p1

lemma checkPockList_dvd_pred {N fuel : ℕ} (hN1 : 1 < N)
    (hfuel : div256Zero fuel (N - 1) = true) :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (prevQ accF : ℕ),
      (∀ t ∈ L, Nat.Prime t.1) →
      (∀ p, Nat.Prime p → p ∣ N → accF ∣ p - 1) →
      (∀ q, q ∈ L.map Prod.fst → Nat.Coprime accF q) →
      checkPockList N fuel L prevQ accF = true →
      ∀ p, Nat.Prime p → p ∣ N → prodFList L accF ∣ p - 1 := by
  intro L
  induction L with
  | nil =>
    intro prevQ accF _ hacc _ _ p hp hpN
    exact hacc p hp hpN
  | cons hd tl ih =>
    intro prevQ accF hprimes hacc hcop hchk p hp hpN
    rcases hd with ⟨q, e, a, inv⟩
    unfold checkPockList at hchk
    simp only [Bool.and_eq_true, nblt_true, nbeq_true] at hchk
    obtain ⟨⟨⟨hprevq, hepos⟩, hf1⟩, hinv, hrest⟩ := hchk
    have hq_prime : Nat.Prime q := hprimes (q, e, a, inv) (List.mem_cons_self ..)
    have hF_dvd : prodFList tl (accF * q ^ e) ∣ N - 1 := by
      have hfin : ∀ L' pq af, checkPockList N fuel L' pq af = true → prodFList L' af ∣ N - 1 := by
        intro L'
        induction L' with
        | nil =>
          intro pq af hc
          unfold checkPockList at hc
          exact Nat.dvd_of_mod_eq_zero (nbeq_true.mp hc)
        | cons x xs ih' =>
          intro pq af hc
          rcases x with ⟨q', e', a', inv'⟩
          unfold checkPockList at hc
          simp only [Bool.and_eq_true] at hc
          exact ih' q' (af * q' ^ e') hc.2.2
      exact hfin tl q (accF * q ^ e) hrest
    have hmul_dvd : accF * q ^ e ∣ prodFList tl (accF * q ^ e) := by
      have hbase : ∀ L' af, af ∣ prodFList L' af := by
        intro L'
        induction L' with
        | nil => intro af; exact dvd_rfl
        | cons x xs ih' =>
          intro af
          rcases x with ⟨q', e', a', inv'⟩
          exact dvd_trans (dvd_mul_right af (q' ^ e')) (ih' _)
      exact hbase tl (accF * q ^ e)
    have hqe_dvd_N1 : q ^ e ∣ N - 1 := dvd_trans (dvd_trans (dvd_mul_left _ _) hmul_dvd) hF_dvd
    have hqe_dvd_p1 : ∀ r, Nat.Prime r → r ∣ N → q ^ e ∣ r - 1 := fun r hr hrN =>
      pock_prime_power_dvd hN1 hr hrN hq_prime hepos hqe_dvd_N1 hfuel hf1 hinv
    have hacc_qe : ∀ r, Nat.Prime r → r ∣ N → accF * q ^ e ∣ r - 1 := by
      intro r hr hrN
      have hcop_q : Nat.Coprime accF q := hcop q (by simp)
      exact (hcop_q.pow_right e).mul_dvd_of_dvd_of_dvd (hacc r hr hrN) (hqe_dvd_p1 r hr hrN)
    have hlt_tl : ∀ t ∈ tl, q < t.1 := by
      have hinc : ∀ L' pq af, checkPockList N fuel L' pq af = true → ∀ t ∈ L', pq < t.1 := by
        intro L'
        induction L' with
        | nil => intro _ _ _ t ht; cases ht
        | cons x xs ih' =>
          intro pq af hc t ht
          rcases x with ⟨q', e', a', inv'⟩
          unfold checkPockList at hc
          simp only [Bool.and_eq_true, nblt_true] at hc
          rcases List.mem_cons.mp ht with rfl | hxs
          · exact hc.1.1.1
          · exact lt_trans hc.1.1.1 (ih' q' _ hc.2.2 t hxs)
      exact hinc tl q (accF * q ^ e) hrest
    have hcop_tl : ∀ q', q' ∈ tl.map Prod.fst → Nat.Coprime (accF * q ^ e) q' := by
      intro q' hq'
      rw [List.mem_map] at hq'
      rcases hq' with ⟨t, ht, rfl⟩
      have h1 : Nat.Coprime accF t.1 := hcop t.1 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
      have ht_prime : Nat.Prime t.1 := hprimes t (List.mem_cons_of_mem _ ht)
      have hne : q ≠ t.1 := (hlt_tl t ht).ne
      have h2 : Nat.Coprime (q ^ e) t.1 :=
        ((Nat.coprime_primes hq_prime ht_prime).mpr hne).pow_left e
      exact h1.mul_left h2
    exact ih q (accF * q ^ e) (fun t ht => hprimes t (List.mem_cons_of_mem _ ht))
      hacc_qe hcop_tl hrest p hp hpN

-- ### 4. Quadratic ring `(ZMod p)[√d]` and generalized Morrison `N + 1`

structure Quad (p d : ℕ) where
  re : ZMod p
  im : ZMod p

lemma Quad.ext {p d : ℕ} {x y : Quad p d} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp only [Quad.mk.injEq]; exact ⟨h1, h2⟩

private instance instCommRingQuad (p d : ℕ) : CommRing (Quad p d) where
  add a b := ⟨a.re + b.re, a.im + b.im⟩
  zero := ⟨0, 0⟩
  neg a := ⟨-a.re, -a.im⟩
  mul a b := ⟨a.re * b.re + (d : ZMod p) * a.im * b.im, a.re * b.im + a.im * b.re⟩
  one := ⟨1, 0⟩
  nsmul n a := ⟨n • a.re, n • a.im⟩
  zsmul n a := ⟨n • a.re, n • a.im⟩
  add_assoc a b c := Quad.ext (add_assoc ..) (add_assoc ..)
  zero_add a := Quad.ext (zero_add _) (zero_add _)
  add_zero a := Quad.ext (add_zero _) (add_zero _)
  add_comm a b := Quad.ext (add_comm ..) (add_comm ..)
  neg_add_cancel a := Quad.ext (neg_add_cancel _) (neg_add_cancel _)
  nsmul_zero a := Quad.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := Quad.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := Quad.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := Quad.ext
    (by change ((n : ℤ) + 1) • a.re = (n : ℤ) • a.re + a.re; rw [add_zsmul, one_zsmul])
    (by change ((n : ℤ) + 1) • a.im = (n : ℤ) • a.im + a.im; rw [add_zsmul, one_zsmul])
  zsmul_neg' n a := Quad.ext
    (by change Int.negSucc n • a.re = -((n.succ : ℤ) • a.re); rw [negSucc_zsmul, natCast_zsmul])
    (by change Int.negSucc n • a.im = -((n.succ : ℤ) • a.im); rw [negSucc_zsmul, natCast_zsmul])
  mul_assoc a b c := Quad.ext
    (by change (a.re * b.re + ↑d * a.im * b.im) * c.re + ↑d * (a.re * b.im + a.im * b.re) * c.im =
          a.re * (b.re * c.re + ↑d * b.im * c.im) + ↑d * a.im * (b.re * c.im + b.im * c.re); ring)
    (by change (a.re * b.re + ↑d * a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
          a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re + ↑d * b.im * c.im); ring)
  one_mul a := Quad.ext
    (by change 1 * a.re + ↑d * 0 * a.im = a.re; ring)
    (by change 1 * a.im + 0 * a.re = a.im; ring)
  mul_one a := Quad.ext
    (by change a.re * 1 + ↑d * a.im * 0 = a.re; ring)
    (by change a.re * 0 + a.im * 1 = a.im; ring)
  mul_comm a b := Quad.ext
    (by change a.re * b.re + ↑d * a.im * b.im = b.re * a.re + ↑d * b.im * a.im; ring)
    (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)
  left_distrib a b c := Quad.ext
    (by change a.re * (b.re + c.re) + ↑d * a.im * (b.im + c.im) =
          (a.re * b.re + ↑d * a.im * b.im) + (a.re * c.re + ↑d * a.im * c.im); ring)
    (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
          (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)
  right_distrib a b c := Quad.ext
    (by change (a.re + b.re) * c.re + ↑d * (a.im + b.im) * c.im =
          (a.re * c.re + ↑d * a.im * c.im) + (b.re * c.re + ↑d * b.im * c.im); ring)
    (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
          (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring)
  zero_mul a := Quad.ext
    (by change 0 * a.re + ↑d * 0 * a.im = 0; ring)
    (by change 0 * a.im + 0 * a.re = 0; ring)
  mul_zero a := Quad.ext
    (by change a.re * 0 + ↑d * a.im * 0 = 0; ring)
    (by change a.re * 0 + a.im * 0 = 0; ring)

lemma quad_add_re {p d : ℕ} (a b : Quad p d) : (a + b).re = a.re + b.re := rfl
lemma quad_add_im {p d : ℕ} (a b : Quad p d) : (a + b).im = a.im + b.im := rfl
lemma quad_mul_re {p d : ℕ} (a b : Quad p d) :
    (a * b).re = a.re * b.re + (d : ZMod p) * a.im * b.im := rfl
lemma quad_mul_im {p d : ℕ} (a b : Quad p d) :
    (a * b).im = a.re * b.im + a.im * b.re := rfl
lemma quad_zero_re {p d : ℕ} : (0 : Quad p d).re = 0 := rfl
lemma quad_zero_im {p d : ℕ} : (0 : Quad p d).im = 0 := rfl
lemma quad_one_re {p d : ℕ} : (1 : Quad p d).re = 1 := rfl
lemma quad_one_im {p d : ℕ} : (1 : Quad p d).im = 0 := rfl

lemma quad_natCast (p d n : ℕ) : ((n : Quad p d)) = ⟨(n : ZMod p), 0⟩ := by
  induction n with
  | zero => exact Quad.ext (by simp [quad_zero_re]) (by simp [quad_zero_im])
  | succ n ih =>
    rw [Nat.cast_succ, ih]
    exact Quad.ext (by simp only [quad_add_re, quad_one_re, Nat.cast_add, Nat.cast_one])
      (by simp only [quad_add_im, quad_one_im, add_zero])

private instance instCharPQuad (p d : ℕ) : CharP (Quad p d) p where
  cast_eq_zero_iff n := by
    rw [quad_natCast]
    constructor
    · intro h
      have hre : (n : ZMod p) = 0 := congrArg Quad.re h
      exact (ZMod.natCast_eq_zero_iff n p).mp hre
    · intro h
      exact Quad.ext ((ZMod.natCast_eq_zero_iff n p).mpr h) rfl

lemma quad_pow_odd_im {p d : ℕ} (v : ZMod p) :
    ∀ k : ℕ, (⟨0, v⟩ : Quad p d) ^ (2 * k + 1) = ⟨0, v ^ (2 * k + 1) * (d : ZMod p) ^ k⟩ := by
  intro k
  induction k with
  | zero =>
    apply Quad.ext <;> simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, ih, sq]
    apply Quad.ext <;> simp only [quad_mul_re, quad_mul_im] <;> ring

lemma quad_pow_pred_or_succ_eq_one {p d : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (hd0 : (d : ZMod p) ≠ 0) (u v : ZMod p) (hnorm : u ^ 2 - (d : ZMod p) * v ^ 2 = 1) :
    (IsSquare (d : ZMod p) → (⟨u, v⟩ : Quad p d) ^ (p - 1) = 1) ∧
    (¬ IsSquare (d : ZMod p) → (⟨u, v⟩ : Quad p d) ^ (p + 1) = 1) := by
  have hp_prime : Nat.Prime p := Fact.out
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by norm_num) hdiv
    have := hp_prime.two_le
    omega
  constructor
  · rintro ⟨s, hs⟩
    have hs2 : s ^ 2 = (d : ZMod p) := by simpa [sq] using hs.symm
    have hs0 : s ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num)] at hs2; exact hd0 hs2.symm
    let φ : Quad p d →+* ZMod p × ZMod p :=
      { toFun := fun x => (x.re + x.im * s, x.re - x.im * s)
        map_one' := by simp [quad_one_re, quad_one_im]
        map_mul' := fun a b => by
          ext <;> simp only [quad_mul_re, quad_mul_im, Prod.fst_mul, Prod.snd_mul]
          · calc (a.re * b.re + ↑d * a.im * b.im) + (a.re * b.im + a.im * b.re) * s
                = (a.re * b.re + s ^ 2 * a.im * b.im) + (a.re * b.im + a.im * b.re) * s := by rw [hs2]
              _ = (a.re + a.im * s) * (b.re + b.im * s) := by ring
          · calc (a.re * b.re + ↑d * a.im * b.im) - (a.re * b.im + a.im * b.re) * s
                = (a.re * b.re + s ^ 2 * a.im * b.im) - (a.re * b.im + a.im * b.re) * s := by rw [hs2]
              _ = (a.re - a.im * s) * (b.re - b.im * s) := by ring
        map_zero' := by simp [quad_zero_re, quad_zero_im]
        map_add' := fun a b => by
          ext <;> simp only [quad_add_re, quad_add_im, Prod.fst_add, Prod.snd_add] <;> ring }
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have h1 : a.re + a.im * s = b.re + b.im * s := congrArg Prod.fst hab
      have h2 : a.re - a.im * s = b.re - b.im * s := congrArg Prod.snd hab
      have hre2 : (2 : ZMod p) * a.re = 2 * b.re := by linear_combination h1 + h2
      have him2 : (2 : ZMod p) * s * a.im = 2 * s * b.im := by linear_combination h1 - h2
      exact Quad.ext (mul_left_cancel₀ h2_ne0 hre2) (mul_left_cancel₀ (mul_ne_zero h2_ne0 hs0) him2)
    have hprod1 : (u + v * s) * (u - v * s) = 1 := by
      calc (u + v * s) * (u - v * s) = u ^ 2 - s ^ 2 * v ^ 2 := by ring
        _ = u ^ 2 - (d : ZMod p) * v ^ 2 := by rw [hs2]
        _ = 1 := hnorm
    have hu1 : u + v * s ≠ 0 := left_ne_zero_of_mul_eq_one hprod1
    have hu2 : u - v * s ≠ 0 := right_ne_zero_of_mul_eq_one hprod1
    apply hφ_inj
    rw [map_pow, map_one]
    ext
    · exact ZMod.pow_card_sub_one_eq_one hu1
    · exact ZMod.pow_card_sub_one_eq_one hu2
  · intro hnsq
    have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
    have hdiv2 : 2 * (p / 2) + 1 = p := by rcases hp_odd with ⟨k, rfl⟩; omega
    have hleg : (d : ZMod p) ^ (p / 2) = -1 := by
      have h1 : (legendreSym p (d : ℤ) : ZMod p) = ((d : ℤ) : ZMod p) ^ (p / 2) :=
        legendreSym.eq_pow p (d : ℤ)
      have h2 : legendreSym p (d : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff]
        simpa using hnsq
      rw [h2] at h1
      simpa using h1.symm
    have hsplit : (⟨u, v⟩ : Quad p d) = ⟨u, 0⟩ + ⟨0, v⟩ :=
      Quad.ext (by simp only [quad_add_re, add_zero]) (by simp only [quad_add_im, zero_add])
    have hfrob : (⟨u, v⟩ : Quad p d) ^ p = ⟨u, -v⟩ := by
      rw [hsplit, add_pow_char]
      have hu_p : (⟨u, 0⟩ : Quad p d) ^ p = ⟨u, 0⟩ := by
        have hpow : ∀ n : ℕ, (⟨u, 0⟩ : Quad p d) ^ n = ⟨u ^ n, 0⟩ := fun n => by
          induction n with
          | zero => exact Quad.ext (by simp [quad_one_re]) (by simp [quad_one_im])
          | succ n ih => rw [pow_succ, ih]; apply Quad.ext <;> simp only [quad_mul_re, quad_mul_im] <;> ring
        rw [hpow p, ZMod.pow_card]
      have hv_p : (⟨0, v⟩ : Quad p d) ^ p = ⟨0, -v⟩ := by
        have hv_p' := quad_pow_odd_im (p := p) (d := d) v (p / 2)
        rw [hdiv2, ZMod.pow_card, hleg] at hv_p'
        simpa using hv_p'
      rw [hu_p, hv_p]
      exact Quad.ext (by simp only [quad_add_re, add_zero]) (by simp only [quad_add_im, zero_add])
    rw [pow_succ, hfrob]
    apply Quad.ext
    · simp only [quad_mul_re, quad_one_re]
      linear_combination hnorm
    · simp only [quad_mul_im, quad_one_im]
      ring

-- Checkpointed 16-bit quadratic-ring exponentiation
def qMul (d m : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  (Nat.mod (Nat.add (Nat.mul a.1 b.1) (Nat.mul d (Nat.mul a.2 b.2))) m,
   Nat.mod (Nat.add (Nat.mul a.1 b.2) (Nat.mul a.2 b.1)) m)

def qPowBits (d m : ℕ) (base : ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, cur => cur
  | fuel + 1, e, cur =>
    let r := qPowBits d m base fuel (Nat.div e 2) cur
    let sq := qMul d m r r
    match Nat.mod e 2 with
    | 0 => sq
    | _ => qMul d m sq base

def checkQPow (d m : ℕ) (base : ℕ × ℕ) (E : ℕ) (target : ℕ × ℕ) :
    List (ℕ × ℕ × ℕ) → ℕ × ℕ → ℕ → Bool
  | [], cur, accE => Nat.beq accE E && Nat.beq cur.1 target.1 && Nat.beq cur.2 target.2
  | (chunk, nx, ny) :: rest, cur, accE =>
    if Nat.blt chunk 65536 then
      let r := qPowBits d m base 16 chunk cur
      if Nat.beq r.1 nx && Nat.beq r.2 ny then
        checkQPow d m base E target rest (nx, ny) (Nat.add (Nat.mul accE 65536) chunk)
      else false
    else false

def qd (p d : ℕ) (x : ℕ × ℕ) : Quad p d := ⟨(x.1 : ZMod p), (x.2 : ZMod p)⟩

lemma toQuad_qMul {m p d : ℕ} (hpm : p ∣ m) (a b : ℕ × ℕ) :
    qd p d (qMul d m a b) = qd p d a * qd p d b := by
  have hmod : ∀ x : ℕ, ((Nat.mod x m : ℕ) : ZMod p) = (x : ZMod p) := fun x => by
    have h1 : x % m + m * (x / m) = x := Nat.mod_add_div x m
    have h2 : ((x % m + m * (x / m) : ℕ) : ZMod p) = (x : ZMod p) := by rw [h1]
    rw [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff m p).mpr hpm, zero_mul, add_zero] at h2
    exact h2
  apply Quad.ext
  · simp only [qd, qMul, quad_mul_re]
    rw [hmod]
    change ((a.1 * b.1 + d * (a.2 * b.2) : ℕ) : ZMod p) = _
    push_cast; ring
  · simp only [qd, qMul, quad_mul_im]
    rw [hmod]
    change ((a.1 * b.2 + a.2 * b.1 : ℕ) : ZMod p) = _
    push_cast; ring

lemma toQuad_qPowBits {m p d : ℕ} (hpm : p ∣ m) (base cur : ℕ × ℕ) :
    ∀ fuel e, e < 2 ^ fuel →
      qd p d (qPowBits d m base fuel e cur) =
        (qd p d cur) ^ (2 ^ fuel) * (qd p d base) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0
    simp [qPowBits]
  | succ fuel ih =>
    intro e he
    have hdiv : e / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
      omega
    unfold qPowBits
    have hih := ih (e / 2) hdiv
    change qd p d (match e % 2 with
      | 0 => qMul d m (qPowBits d m base fuel (e / 2) cur) (qPowBits d m base fuel (e / 2) cur)
      | _ => qMul d m (qMul d m (qPowBits d m base fuel (e / 2) cur) (qPowBits d m base fuel (e / 2) cur)) base) = _
    rcases Nat.mod_two_eq_zero_or_one e with hm0 | hm1
    · rw [hm0]
      change qd p d (qMul d m (qPowBits d m base fuel (e / 2) cur) (qPowBits d m base fuel (e / 2) cur)) = _
      rw [toQuad_qMul hpm, hih]
      calc (qd p d cur ^ 2 ^ fuel * qd p d base ^ (e / 2)) *
            (qd p d cur ^ 2 ^ fuel * qd p d base ^ (e / 2))
          = (qd p d cur ^ 2 ^ fuel * qd p d cur ^ 2 ^ fuel) *
            (qd p d base ^ (e / 2) * qd p d base ^ (e / 2)) := by ring
        _ = qd p d cur ^ (2 ^ (fuel + 1)) * qd p d base ^ e := by
            rw [← pow_add, ← pow_add, show 2 ^ fuel + 2 ^ fuel = 2 ^ (fuel + 1) by ring,
              show e / 2 + e / 2 = e by omega]
    · rw [hm1]
      change qd p d (qMul d m (qMul d m (qPowBits d m base fuel (e / 2) cur) (qPowBits d m base fuel (e / 2) cur)) base) = _
      rw [toQuad_qMul hpm, toQuad_qMul hpm, hih]
      calc (qd p d cur ^ 2 ^ fuel * qd p d base ^ (e / 2)) *
            (qd p d cur ^ 2 ^ fuel * qd p d base ^ (e / 2)) * qd p d base
          = (qd p d cur ^ 2 ^ fuel * qd p d cur ^ 2 ^ fuel) *
            (qd p d base ^ (e / 2) * qd p d base ^ (e / 2) * qd p d base) := by ring
        _ = qd p d cur ^ (2 ^ (fuel + 1)) * qd p d base ^ e := by
            rw [← pow_add, ← pow_add, ← pow_succ, show 2 ^ fuel + 2 ^ fuel = 2 ^ (fuel + 1) by ring,
              show e / 2 + e / 2 + 1 = e by omega]

lemma checkQPow_spec {m p d : ℕ} (hpm : p ∣ m) (base target : ℕ × ℕ) (E : ℕ) :
    ∀ (steps : List (ℕ × ℕ × ℕ)) (cur : ℕ × ℕ) (accE : ℕ),
      qd p d cur = (qd p d base) ^ accE →
      checkQPow d m base E target steps cur accE = true →
      (qd p d base) ^ E = qd p d target := by
  intro steps
  induction steps with
  | nil =>
    intro cur accE hcur hchk
    unfold checkQPow at hchk
    simp only [Bool.and_eq_true, nbeq_true] at hchk
    obtain ⟨⟨rfl, h1⟩, h2⟩ := hchk
    rw [← hcur]
    exact Quad.ext (by simp [qd, h1]) (by simp [qd, h2])
  | cons hd tl ih =>
    intro cur accE hcur hchk
    rcases hd with ⟨chunk, nx, ny⟩
    unfold checkQPow at hchk
    by_cases hlt : chunk < 65536
    · have hb1 : Nat.blt chunk 65536 = true := nblt_true.mpr hlt
      rw [hb1] at hchk; simp only [↓reduceIte] at hchk
      set r := qPowBits d m base 16 chunk cur
      by_cases hr : r.1 = nx ∧ r.2 = ny
      · have hb2 : (Nat.beq r.1 nx && Nat.beq r.2 ny) = true := by
          simp [hr.1, hr.2]
        rw [hb2] at hchk; simp only [↓reduceIte] at hchk
        have hnext : qd p d (nx, ny) = (qd p d base) ^ (accE * 65536 + chunk) := by
          have hr_eq : qd p d (nx, ny) = qd p d r := Quad.ext (by simp [qd, hr.1]) (by simp [qd, hr.2])
          rw [hr_eq, toQuad_qPowBits hpm base cur 16 chunk (by norm_num; exact hlt), hcur,
            ← pow_mul, ← pow_add]
          rfl
        exact ih (nx, ny) (accE * 65536 + chunk) hnext hchk
      · have hb2 : (Nat.beq r.1 nx && Nat.beq r.2 ny) = false := by
          cases h1 : Nat.beq r.1 nx <;> cases h2 : Nat.beq r.2 ny <;> simp_all
        rw [hb2] at hchk; simp at hchk
    · have hb1 : Nat.blt chunk 65536 = false := nblt_false.mpr hlt
      rw [hb1] at hchk; simp at hchk

-- Morrison witness for a single `(q, e)` with fixed `d` and `(u, v)`
-- Format: `(q, e, u, v, steps_full, rx, ry, steps_q, isY, inv)`
structure MorrItem where
  q : ℕ
  e : ℕ
  u : ℕ
  v : ℕ
  stepsFull : List (ℕ × ℕ × ℕ)
  rx : ℕ
  ry : ℕ
  stepsQ : List (ℕ × ℕ × ℕ)
  isY : Bool
  inv : ℕ

def checkMorrItem (N d : ℕ) (it : MorrItem) : Bool :=
  Nat.blt 0 it.e &&
  Nat.beq (Nat.mod (Nat.mul it.u it.u) N) (Nat.mod (Nat.add 1 (Nat.mul d (Nat.mul it.v it.v))) N) &&
  checkQPow d N (it.u, it.v) (Nat.add N 1) (1, 0) it.stepsFull (1, 0) 0 &&
  checkQPow d N (it.u, it.v) (Nat.div (Nat.add N 1) it.q) (it.rx, it.ry) it.stepsQ (1, 0) 0 &&
  (if it.isY then Nat.beq (Nat.mod (Nat.mul it.ry it.inv) N) 1
   else Nat.beq (Nat.mod (Nat.mul (Nat.sub (Nat.add it.rx N) 1) it.inv) N) 1)

def checkMorrList (N d : ℕ) : List MorrItem → ℕ → ℕ → Bool
  | [], _, accF => Nat.beq (Nat.mod (Nat.add N 1) accF) 0
  | it :: rest, prevQ, accF =>
    Nat.blt prevQ it.q && checkMorrItem N d it &&
    checkMorrList N d rest it.q (Nat.mul accF (Nat.pow it.q it.e))

def prodMorrList : List MorrItem → ℕ → ℕ
  | [], acc => acc
  | it :: rest, acc => prodMorrList rest (Nat.mul acc (Nat.pow it.q it.e))

lemma morr_prime_power_dvd {N d invD p : ℕ} (hN_odd : N % 2 = 1) (hN1 : 1 < N)
    (hp_prime : Nat.Prime p) (hpN : p ∣ N)
    (hinvD : (d * invD) % N = 1)
    {it : MorrItem} (hq_prime : Nat.Prime it.q) (hqe_dvd : it.q ^ it.e ∣ N + 1)
    (hchk : checkMorrItem N d it = true) :
    (IsSquare (d : ZMod p) → it.q ^ it.e ∣ p - 1) ∧
    (¬ IsSquare (d : ZMod p) → it.q ^ it.e ∣ p + 1) := by
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp2 : p ≠ 2 := by
    intro h2; rw [h2] at hpN; have := Nat.mod_eq_zero_of_dvd hpN; omega
  have hd0 : (d : ZMod p) ≠ 0 := by
    intro h0
    exact coprime_of_mul_mod_one hp_prime hpN hinvD ((ZMod.natCast_eq_zero_iff d p).mp h0)
  unfold checkMorrItem at hchk
  simp only [Bool.and_eq_true, nblt_true, nbeq_true] at hchk
  obtain ⟨⟨⟨⟨he_pos, hnorm_nat⟩, hfull⟩, hqpow⟩, hinv⟩ := hchk
  have hnorm : ((it.u : ZMod p)) ^ 2 - (d : ZMod p) * ((it.v : ZMod p)) ^ 2 = 1 := by
    have hmod_eq : ∀ x y : ℕ, x % N = y % N → (x : ZMod p) = (y : ZMod p) := fun x y h => by
      have hsub : ∀ z : ℕ, ((z % N : ℕ) : ZMod p) = (z : ZMod p) := fun z => by
        have h1 := Nat.mod_add_div z N
        have h2 : ((z % N + N * (z / N) : ℕ) : ZMod p) = (z : ZMod p) := by rw [h1]
        rw [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff N p).mpr hpN, zero_mul, add_zero] at h2
        exact h2
      rw [← hsub x, h, hsub y]
    have hcast := hmod_eq (it.u * it.u) (1 + d * (it.v * it.v)) hnorm_nat
    push_cast at hcast
    linear_combination hcast
  set α : Quad p d := qd p d (it.u, it.v)
  have h1_init : qd p d (1, 0) = α ^ 0 := Quad.ext (by simp [qd, quad_one_re]) (by simp [qd, quad_one_im])
  have hα_full : α ^ (N + 1) = 1 := by
    have h := checkQPow_spec hpN (it.u, it.v) (1, 0) (N + 1) it.stepsFull (1, 0) 0 h1_init hfull
    exact h.trans (Quad.ext (by simp [qd, quad_one_re]) (by simp [qd, quad_one_im]))
  have hα_q : α ^ ((N + 1) / it.q) = qd p d (it.rx, it.ry) :=
    checkQPow_spec hpN (it.u, it.v) (it.rx, it.ry) ((N + 1) / it.q) it.stepsQ (1, 0) 0 h1_init hqpow
  have hα_q_ne1 : α ^ ((N + 1) / it.q) ≠ 1 := by
    intro h1
    rw [hα_q] at h1
    cases hy_flag : it.isY
    · rw [hy_flag] at hinv
      simp only [Bool.false_eq_true, ↓reduceIte, nbeq_true] at hinv
      have hre : (it.rx : ZMod p) = 1 := congrArg Quad.re h1
      have hdiv : p ∣ it.rx + N - 1 := by
        have hcast : ((it.rx + N - 1 : ℕ) : ZMod p) = 0 := by
          have hle : 1 ≤ it.rx + N := by omega
          rw [Nat.cast_sub hle, Nat.cast_add, hre, (ZMod.natCast_eq_zero_iff N p).mpr hpN]
          ring
        exact (ZMod.natCast_eq_zero_iff _ p).mp hcast
      exact coprime_of_mul_mod_one hp_prime hpN hinv hdiv
    · rw [hy_flag] at hinv
      simp only [↓reduceIte, nbeq_true] at hinv
      have him : (it.ry : ZMod p) = 0 := congrArg Quad.im h1
      have hdiv : p ∣ it.ry := (ZMod.natCast_eq_zero_iff _ p).mp him
      exact coprime_of_mul_mod_one hp_prime hpN hinv hdiv
  have hord_dvd : orderOf α ∣ N + 1 := orderOf_dvd_of_pow_eq_one hα_full
  have hord_ndvd : ¬ orderOf α ∣ (N + 1) / it.q := fun h =>
    hα_q_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hqe_dvd_ord : it.q ^ it.e ∣ orderOf α := by
    rcases hord_dvd with ⟨k, hk⟩
    have hq_ndvd_k : ¬ it.q ∣ k := by
      intro hqk
      rcases hqk with ⟨m, rfl⟩
      apply hord_ndvd
      refine ⟨m, ?_⟩
      have : (orderOf α * (it.q * m)) / it.q = orderOf α * m := by
        rw [show orderOf α * (it.q * m) = (orderOf α * m) * it.q by ring,
          Nat.mul_div_cancel _ hq_prime.pos]
      rw [hk, this]
    have hcop : Nat.Coprime (it.q ^ it.e) k := (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_k).pow_left it.e
    rw [hk] at hqe_dvd
    exact hcop.dvd_of_dvd_mul_right hqe_dvd
  obtain ⟨hsq, hnsq⟩ := quad_pow_pred_or_succ_eq_one hp2 hd0 (it.u : ZMod p) (it.v : ZMod p) hnorm
  exact ⟨fun hs => dvd_trans hqe_dvd_ord (orderOf_dvd_of_pow_eq_one (hsq hs)),
    fun hns => dvd_trans hqe_dvd_ord (orderOf_dvd_of_pow_eq_one (hnsq hns))⟩

lemma checkMorrList_dvd_pm {N d invD : ℕ} (hN_odd : N % 2 = 1) (hN1 : 1 < N)
    (hinvD : (d * invD) % N = 1) :
    ∀ (L : List MorrItem) (prevQ accF : ℕ),
      (∀ it ∈ L, Nat.Prime it.q) →
      (∀ p, Nat.Prime p → p ∣ N →
        (IsSquare (d : ZMod p) → accF ∣ p - 1) ∧ (¬ IsSquare (d : ZMod p) → accF ∣ p + 1)) →
      (∀ q, q ∈ L.map MorrItem.q → Nat.Coprime accF q) →
      checkMorrList N d L prevQ accF = true →
      ∀ p, Nat.Prime p → p ∣ N →
        (IsSquare (d : ZMod p) → prodMorrList L accF ∣ p - 1) ∧
        (¬ IsSquare (d : ZMod p) → prodMorrList L accF ∣ p + 1) := by
  intro L
  induction L with
  | nil =>
    intro prevQ accF _ hacc _ _ p hp hpN
    exact hacc p hp hpN
  | cons it tl ih =>
    intro prevQ accF hprimes hacc hcop hchk p hp hpN
    unfold checkMorrList at hchk
    simp only [Bool.and_eq_true, nblt_true] at hchk
    obtain ⟨⟨hprevq, hit⟩, hrest⟩ := hchk
    have hq_prime : Nat.Prime it.q := hprimes it (List.mem_cons_self ..)
    have hF_dvd : prodMorrList tl (accF * it.q ^ it.e) ∣ N + 1 := by
      have hfin : ∀ L' pq af, checkMorrList N d L' pq af = true → prodMorrList L' af ∣ N + 1 := by
        intro L'
        induction L' with
        | nil =>
          intro pq af hc; unfold checkMorrList at hc
          exact Nat.dvd_of_mod_eq_zero (nbeq_true.mp hc)
        | cons x xs ih' =>
          intro pq af hc; unfold checkMorrList at hc; simp only [Bool.and_eq_true] at hc
          exact ih' x.q (af * x.q ^ x.e) hc.2
      exact hfin tl it.q (accF * it.q ^ it.e) hrest
    have hmul_dvd : accF * it.q ^ it.e ∣ prodMorrList tl (accF * it.q ^ it.e) := by
      have hbase : ∀ L' af, af ∣ prodMorrList L' af := by
        intro L'
        induction L' with
        | nil => intro af; exact dvd_rfl
        | cons x xs ih' => intro af; exact dvd_trans (dvd_mul_right af (x.q ^ x.e)) (ih' _)
      exact hbase tl (accF * it.q ^ it.e)
    have hqe_dvd_N1 : it.q ^ it.e ∣ N + 1 := dvd_trans (dvd_trans (dvd_mul_left _ _) hmul_dvd) hF_dvd
    have hacc_qe : ∀ r, Nat.Prime r → r ∣ N →
        (IsSquare (d : ZMod r) → accF * it.q ^ it.e ∣ r - 1) ∧
        (¬ IsSquare (d : ZMod r) → accF * it.q ^ it.e ∣ r + 1) := by
      intro r hr hrN
      have hcop_q : Nat.Coprime accF it.q := hcop it.q (by simp)
      obtain ⟨h1, h2⟩ := hacc r hr hrN
      obtain ⟨h3, h4⟩ := morr_prime_power_dvd hN_odd hN1 hr hrN hinvD hq_prime hqe_dvd_N1 hit
      exact ⟨fun hs => (hcop_q.pow_right it.e).mul_dvd_of_dvd_of_dvd (h1 hs) (h3 hs),
        fun hns => (hcop_q.pow_right it.e).mul_dvd_of_dvd_of_dvd (h2 hns) (h4 hns)⟩
    have hlt_tl : ∀ t ∈ tl, it.q < t.q := by
      have hinc : ∀ L' pq af, checkMorrList N d L' pq af = true → ∀ t ∈ L', pq < t.q := by
        intro L'
        induction L' with
        | nil => intro _ _ _ t ht; cases ht
        | cons x xs ih' =>
          intro pq af hc t ht; unfold checkMorrList at hc
          simp only [Bool.and_eq_true, nblt_true] at hc
          rcases List.mem_cons.mp ht with rfl | hxs
          · exact hc.1.1
          · exact lt_trans hc.1.1 (ih' x.q _ hc.2 t hxs)
      exact hinc tl it.q (accF * it.q ^ it.e) hrest
    have hcop_tl : ∀ q', q' ∈ tl.map MorrItem.q → Nat.Coprime (accF * it.q ^ it.e) q' := by
      intro q' hq'
      rw [List.mem_map] at hq'
      rcases hq' with ⟨t, ht, rfl⟩
      have h1 : Nat.Coprime accF t.q := hcop t.q (by simp; right; exact ⟨t, ht, rfl⟩)
      have ht_prime : Nat.Prime t.q := hprimes t (List.mem_cons_of_mem _ ht)
      have h2 : Nat.Coprime (it.q ^ it.e) t.q :=
        ((Nat.coprime_primes hq_prime ht_prime).mpr (hlt_tl t ht).ne).pow_left it.e
      exact h1.mul_left h2
    exact ih it.q (accF * it.q ^ it.e) (fun t ht => hprimes t (List.mem_cons_of_mem _ ht))
      hacc_qe hcop_tl hrest p hp hpN

-- ### 5. Four final primality deduction rules: Pocklington (sq/cube), Morrison (sq/cube), Combined

lemma not_sq_of_between {d t : ℕ} (h1 : t * t < d) (h2 : d < (t + 1) * (t + 1)) :
    ∀ k : ℕ, k * k ≠ d := by
  intro k hk
  by_cases hkt : k ≤ t
  · have : k * k ≤ t * t := Nat.mul_le_mul hkt hkt
    omega
  · have hge : t + 1 ≤ k := by omega
    have : (t + 1) * (t + 1) ≤ k * k := Nat.mul_le_mul hge hge
    omega

lemma dvd_pred_of_all_prime_dvd_pred {F : ℕ} :
    ∀ m : ℕ, 1 ≤ m → (∀ p, Nat.Prime p → p ∣ m → F ∣ p - 1) → m % F = 1 % F := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hall
    rcases Nat.eq_or_lt_of_le hm1 with rfl | hgt1
    · rfl
    · set p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      rcases hpm with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk; omega
      have hkm : k < m := by
        have hp2 := hp.two_le
        nlinarith
      have hk_mod : k % F = 1 % F :=
        ih k hkm hk1 fun q hq hqk => hall q hq (by rw [hk]; exact dvd_mul_of_dvd_right hqk p)
      have hp_mod : p % F = 1 % F := by
        have h1 : F ∣ p - 1 := hall p hp ⟨k, hk⟩
        rcases h1 with ⟨c, hc⟩
        have hp1 : 1 ≤ p := hp.one_le
        have hpeq : p = 1 + F * c := by omega
        rw [hpeq, Nat.add_mul_mod_self_left]
      rw [hk, Nat.mul_mod, hp_mod, hk_mod, ← Nat.mul_mod, one_mul]

lemma pc2 {N F fuel : ℕ} (hN1 : 1 < N) (hF2 : N < F * F)
    (L : List (ℕ × ℕ × ℕ × ℕ)) (hF_eq : prodFList L 1 = F)
    (hfuel : div256Zero fuel (N - 1) = true)
    (hprimes : ∀ t ∈ L, Nat.Prime t.1)
    (hchk : checkPockList N fuel L 0 1 = true) : Nat.Prime N := by
  have hdvd : ∀ p, Nat.Prime p → p ∣ N → F ∣ p - 1 := by
    intro p hp hpN
    rw [← hF_eq]
    exact checkPockList_dvd_pred hN1 hfuel L 0 1 hprimes (fun _ _ _ => one_dvd _)
      (fun _ _ => Nat.coprime_one_left _) hchk p hp hpN
  by_contra hcomp
  have hp : Nat.Prime N.minFac := Nat.minFac_prime (by omega)
  have hsq : N.minFac * N.minFac ≤ N := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hcomp
  have hFp : F ∣ N.minFac - 1 := hdvd N.minFac hp (Nat.minFac_dvd N)
  have hle : F ≤ N.minFac - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
  have : F * F ≤ N.minFac * N.minFac := Nat.mul_le_mul (by omega) (by omega)
  omega

lemma pc3 {N F fuel t : ℕ} (hN1 : 1 < N) (hF1 : 1 < F) (hF3 : N < F * F * F)
    (L : List (ℕ × ℕ × ℕ × ℕ)) (hF_eq : prodFList L 1 = F)
    (hfuel : div256Zero fuel (N - 1) = true)
    (hprimes : ∀ x ∈ L, Nat.Prime x.1)
    (hchk : checkPockList N fuel L 0 1 = true)
    (hnsq : let R := (N - 1) / F; let s := R / F; let r := R % F;
      r * r < 4 * s ∨ (t * t < r * r - 4 * s ∧ r * r - 4 * s < (t + 1) * (t + 1))) :
    Nat.Prime N := by
  have hdvd : ∀ p, Nat.Prime p → p ∣ N → F ∣ p - 1 := by
    intro p hp hpN
    rw [← hF_eq]
    exact checkPockList_dvd_pred hN1 hfuel L 0 1 hprimes (fun _ _ _ => one_dvd _)
      (fun _ _ => Nat.coprime_one_left _) hchk p hp hpN
  have hFN1 : F ∣ N - 1 := by
    have hfin : ∀ L' pq af, checkPockList N fuel L' pq af = true → prodFList L' af ∣ N - 1 := by
      intro L'; induction L' with
      | nil => intro pq af hc; exact Nat.dvd_of_mod_eq_zero (nbeq_true.mp hc)
      | cons x xs ih' =>
        intro pq af hc; rcases x with ⟨q', e', a', inv'⟩
        unfold checkPockList at hc; simp only [Bool.and_eq_true] at hc
        exact ih' q' (af * q' ^ e') hc.2.2
    rw [← hF_eq]; exact hfin L 0 1 hchk
  by_contra hcomp
  set p := N.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hpm : p ∣ N := Nat.minFac_dvd N
  rcases hpm with ⟨q, hNq⟩
  have hq_gt1 : 1 < q := by
    have hne : p ≠ N := fun h => hcomp (h ▸ hp)
    have : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hNq; omega
    have : q ≠ 1 := by intro h1; rw [h1, mul_one] at hNq; exact hne hNq.symm
    omega
  have hp_mod : F ∣ p - 1 := hdvd p hp ⟨q, hNq⟩
  have hq_mod : q % F = 1 % F :=
    dvd_pred_of_all_prime_dvd_pred q (by omega) fun r hr hrq =>
      hdvd r hr (by rw [hNq]; exact dvd_mul_of_dvd_right hrq p)
  rcases hp_mod with ⟨a, ha⟩
  have hp_eq : p = a * F + 1 := by
    have hp1 := hp.one_le
    rw [mul_comm] at ha; omega
  have ha_pos : 1 ≤ a := by
    by_contra ha0; push Not at ha0; have : a = 0 := by omega
    rw [this, zero_mul, zero_add] at hp_eq; have := hp.two_le; omega
  set b := q / F
  have hq_eq : q = b * F + 1 := by
    have h1 := Nat.div_add_mod q F
    rw [hq_mod, Nat.mod_eq_of_lt hF1, mul_comm] at h1
    exact h1.symm
  have hb_pos : 1 ≤ b := by
    by_contra hb0; push Not at hb0
    have hb_eq0 : b = 0 := Nat.lt_one_iff.mp hb0
    rw [hb_eq0, zero_mul, zero_add] at hq_eq; omega
  have hN_exp : N = a * b * F * F + (a + b) * F + 1 := by
    calc N = p * q := hNq
      _ = (a * F + 1) * (b * F + 1) := by rw [hp_eq, hq_eq]
      _ = a * b * F * F + (a + b) * F + 1 := by ring
  have hab_lt : a + b < F := by
    by_contra hge; push Not at hge
    have hab_mul : F - 1 ≤ a * b := by
      have h1 : a + b - 1 ≤ a * b := by
        zify [ha_pos, hb_pos, show 1 ≤ a + b by omega]
        nlinarith [show (0 : ℤ) ≤ (a - 1) * (b - 1) by nlinarith]
      omega
    have h1 : (F - 1) * F * F ≤ a * b * F * F :=
      Nat.mul_le_mul_right F (Nat.mul_le_mul_right F hab_mul)
    have h2 : F * F ≤ (a + b) * F := Nat.mul_le_mul_right F hge
    have hFsub : (F - 1) * F * F + F * F = F * F * F := by
      have hF1' : 1 ≤ F := by omega
      calc (F - 1) * F * F + F * F = ((F - 1) + 1) * F * F := by ring
        _ = F * F * F := by rw [Nat.sub_add_cancel hF1']
    omega
  have hR_eq : (N - 1) / F = a * b * F + (a + b) := by
    have hNsub : N - 1 = (a * b * F + (a + b)) * F := by
      rw [hN_exp]; simp only [Nat.add_sub_cancel]; ring
    rw [hNsub, Nat.mul_div_cancel _ (by omega)]
  have hs_eq : ((N - 1) / F) / F = a * b := by
    rw [hR_eq, show a * b * F + (a + b) = (a + b) + F * (a * b) by ring,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hab_lt, zero_add]
  have hr_eq : ((N - 1) / F) % F = a + b := by
    rw [hR_eq, show a * b * F + (a + b) = (a + b) + F * (a * b) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hab_lt]
  dsimp only at hnsq
  rw [hs_eq, hr_eq] at hnsq
  have h4ab : 4 * (a * b) ≤ (a + b) * (a + b) := by
    have hz : (4 * (a * b) : ℤ) ≤ ((a + b) * (a + b) : ℤ) := by nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
    exact_mod_cast hz
  rcases hnsq with hlt | ⟨h1, h2⟩
  · omega
  · have hdiff : ∀ x y : ℕ, (x + y) * (x + y) - 4 * (x * y) =
        (if y ≤ x then x - y else y - x) * (if y ≤ x then x - y else y - x) := fun x y => by
      have h4xy : 4 * (x * y) ≤ (x + y) * (x + y) := by
        have hz : (4 * (x * y) : ℤ) ≤ ((x + y) * (x + y) : ℤ) := by nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ))]
        exact_mod_cast hz
      by_cases hyx : y ≤ x
      · rw [if_pos hyx]; zify [hyx, h4xy]; ring
      · rw [if_neg hyx]
        have hxy : x ≤ y := by omega
        zify [hxy, h4xy]; ring
    exact not_sq_of_between h1 h2 (if b ≤ a then a - b else b - a) (hdiff a b).symm

lemma prime_of_morr_sq {N F d invD : ℕ} (hN_odd : N % 2 = 1) (hN1 : 1 < N)
    (hF1 : 1 < F) (hF2 : N < (F - 1) * (F - 1))
    (hinvD : (d * invD) % N = 1)
    (L : List MorrItem) (hF_eq : prodMorrList L 1 = F)
    (hprimes : ∀ it ∈ L, Nat.Prime it.q)
    (hchk : checkMorrList N d L 0 1 = true) : Nat.Prime N := by
  have hdvd : ∀ p, Nat.Prime p → p ∣ N → F ∣ p - 1 ∨ F ∣ p + 1 := by
    intro p hp hpN
    have h := checkMorrList_dvd_pm hN_odd hN1 hinvD L 0 1 hprimes
      (fun _ _ _ => ⟨fun _ => one_dvd _, fun _ => one_dvd _⟩)
      (fun _ _ => Nat.coprime_one_left _) hchk p hp hpN
    rw [hF_eq] at h
    by_cases hs : IsSquare (d : ZMod p)
    · exact Or.inl (h.1 hs)
    · exact Or.inr (h.2 hs)
  by_contra hcomp
  have hp : Nat.Prime N.minFac := Nat.minFac_prime (by omega)
  have hsq : N.minFac * N.minFac ≤ N := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hcomp
  have hle : F - 1 ≤ N.minFac := by
    rcases hdvd N.minFac hp (Nat.minFac_dvd N) with h1 | h2
    · have := Nat.le_of_dvd (by have := hp.two_le; omega) h1; omega
    · have := Nat.le_of_dvd (by omega) h2; omega
  have : (F - 1) * (F - 1) ≤ N.minFac * N.minFac := Nat.mul_le_mul hle hle
  omega

lemma mod_pm_one_of_all_prime {F : ℕ} (hF : 2 < F) :
    ∀ m : ℕ, 1 ≤ m → (∀ p, Nat.Prime p → p ∣ m → F ∣ p - 1 ∨ F ∣ p + 1) →
      m % F = 1 ∨ (m + 1) % F = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hall
    rcases Nat.eq_or_lt_of_le hm1 with rfl | hgt1
    · left; exact Nat.mod_eq_of_lt (by omega)
    · set p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      rcases Nat.minFac_dvd m with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0; have : k = 0 := by omega
        rw [this, mul_zero] at hk; omega
      have hkm : k < m := by have := hp.two_le; nlinarith
      have hkm_mod := ih k hkm hk1 fun q hq hqk => hall q hq (by rw [hk]; exact dvd_mul_of_dvd_right hqk p)
      have hpm_mod : p % F = 1 ∨ (p + 1) % F = 0 := by
        rcases hall p hp ⟨k, hk⟩ with h1 | h2
        · left
          rcases h1 with ⟨c, hc⟩
          have hp1 := hp.one_le
          have : p = 1 + F * c := by omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        · right; exact Nat.mod_eq_zero_of_dvd h2
      rcases hpm_mod with hp1 | hp2 <;> rcases hkm_mod with hk1' | hk2'
      · left; rw [hk, Nat.mul_mod, hp1, hk1', one_mul, Nat.mod_eq_of_lt (by omega)]
      · right
        have hF_k : F ∣ k + 1 := Nat.dvd_of_mod_eq_zero hk2'
        have hF_p : F ∣ p - 1 := by
          have := Nat.div_add_mod p F; rw [hp1] at this; exact ⟨p / F, by omega⟩
        rcases hF_p with ⟨a, ha⟩; rcases hF_k with ⟨b, hb⟩
        have : m + 1 = F * (a * k + b) := by
          have hp_le := hp.one_le
          zify [hp_le] at ha ⊢; nlinarith
        rw [this, Nat.mul_mod_right]
      · right
        have hF_p : F ∣ p + 1 := Nat.dvd_of_mod_eq_zero hp2
        have hF_k : F ∣ k - 1 := by
          have := Nat.div_add_mod k F; rw [hk1'] at this; exact ⟨k / F, by omega⟩
        rcases hF_p with ⟨a, ha⟩; rcases hF_k with ⟨b, hb⟩
        have : m + 1 = F * (a * k - b) := by
          have h1 : (p + 1) * k = F * (a * k) := by rw [ha]; ring
          have h2 : k - 1 = F * b := hb
          have h3 : m + 1 + (k - 1) = (p + 1) * k := by
            rw [hk]; zify [hk1]; ring
          have h4 : F * b ≤ F * (a * k) := by omega
          have h5 : b ≤ a * k := Nat.le_of_mul_le_mul_left h4 (by omega)
          zify [h5]; zify [hk1] at h2 h3; linarith
        rw [this, Nat.mul_mod_right]
      · left
        have hF_p : F ∣ p + 1 := Nat.dvd_of_mod_eq_zero hp2
        have hF_k : F ∣ k + 1 := Nat.dvd_of_mod_eq_zero hk2'
        rcases hF_p with ⟨a, ha⟩; rcases hF_k with ⟨b, hb⟩
        have ha1 : 1 ≤ a := by nlinarith
        have hb1 : 1 ≤ b := by nlinarith
        have : m = 1 + F * (a * b * F - a - b) := by
          have h1 : a + b ≤ a * b * F := by nlinarith
          have hpz : (p : ℤ) = (F : ℤ) * a - 1 := by omega
          have hkz : (k : ℤ) = (F : ℤ) * b - 1 := by omega
          have hz : (m : ℤ) = 1 + (F : ℤ) * ((a : ℤ) * b * F - a - b) := by
            rw [hk]; push_cast; rw [hpz, hkz]; ring
          have hle1 : a ≤ a * b * F := by nlinarith
          have hle2 : b ≤ a * b * F - a := by omega
          have hsub : ((a * b * F - a - b : ℕ) : ℤ) = (a : ℤ) * b * F - a - b := by
            rw [Nat.cast_sub hle2, Nat.cast_sub hle1]; push_cast; ring
          have heq_z : (m : ℤ) = ((1 + F * (a * b * F - a - b) : ℕ) : ℤ) := by
            rw [Nat.cast_add, Nat.cast_mul, hsub]; exact hz
          exact_mod_cast heq_z
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma prime_of_morr_cube {N F d invD t1 t2 : ℕ} (hN_odd : N % 2 = 1) (hN1 : 1 < N)
    (hF2 : 2 < F) (hF3 : N < (F - 1) * (F * F + 1))
    (hinvD : (d * invD) % N = 1)
    (L : List MorrItem) (hF_eq : prodMorrList L 1 = F)
    (hprimes : ∀ it ∈ L, Nat.Prime it.q)
    (hchk : checkMorrList N d L 0 1 = true)
    (hnsq : let R := (N + 1) / F; let s := R / F; let r := R % F;
      (t1 * t1 < r * r + 4 * s ∧ r * r + 4 * s < (t1 + 1) * (t1 + 1)) ∧
      (t2 * t2 < (F - r) * (F - r) + 4 * (s + 1) ∧ (F - r) * (F - r) + 4 * (s + 1) < (t2 + 1) * (t2 + 1))) :
    Nat.Prime N := by
  have hdvd : ∀ p, Nat.Prime p → p ∣ N → F ∣ p - 1 ∨ F ∣ p + 1 := by
    intro p hp hpN
    have h := checkMorrList_dvd_pm hN_odd hN1 hinvD L 0 1 hprimes
      (fun _ _ _ => ⟨fun _ => one_dvd _, fun _ => one_dvd _⟩)
      (fun _ _ => Nat.coprime_one_left _) hchk p hp hpN
    rw [hF_eq] at h
    by_cases hs : IsSquare (d : ZMod p)
    · exact Or.inl (h.1 hs)
    · exact Or.inr (h.2 hs)
  have hFN1 : F ∣ N + 1 := by
    have hfin : ∀ L' pq af, checkMorrList N d L' pq af = true → prodMorrList L' af ∣ N + 1 := by
      intro L'; induction L' with
      | nil => intro pq af hc; exact Nat.dvd_of_mod_eq_zero (nbeq_true.mp hc)
      | cons x xs ih' =>
        intro pq af hc; unfold checkMorrList at hc; simp only [Bool.and_eq_true] at hc
        exact ih' x.q _ hc.2
    rw [← hF_eq]; exact hfin L 0 1 hchk
  by_contra hcomp
  set p := N.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  rcases Nat.minFac_dvd N with ⟨q, hNq⟩
  have hq_gt1 : 1 < q := by
    have hne : p ≠ N := fun h => hcomp (h ▸ hp)
    have : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hNq; omega
    have : q ≠ 1 := by intro h1; rw [h1, mul_one] at hNq; exact hne hNq.symm
    omega
  have hp_mod := mod_pm_one_of_all_prime hF2 p hp.one_le (fun r hr hrp => hdvd r hr (dvd_trans hrp ⟨q, hNq⟩))
  have hq_mod := mod_pm_one_of_all_prime hF2 q (by omega) (fun r hr hrq => hdvd r hr (by rw [hNq]; exact dvd_mul_of_dvd_right hrq p))
  have hpair : ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ u * v = N ∧ u % F = 1 ∧ (v + 1) % F = 0 := by
    rcases hp_mod with hp1 | hp2 <;> rcases hq_mod with hq1 | hq2
    · exfalso
      have hNmod : N % F = 1 := by rw [hNq, Nat.mul_mod, hp1, hq1, one_mul, Nat.mod_eq_of_lt (by omega)]
      have hN1mod : (N + 1) % F = 0 := Nat.mod_eq_zero_of_dvd hFN1
      have h2mod : (N + 1) % F = 2 := by
        rw [Nat.add_mod, hNmod, Nat.mod_eq_of_lt (by omega : 1 < F), Nat.mod_eq_of_lt hF2]
      omega
    · exact ⟨p, q, hp.one_lt, hq_gt1, hNq.symm, hp1, hq2⟩
    · exact ⟨q, p, hq_gt1, hp.one_lt, by rw [mul_comm, ← hNq], hq1, hp2⟩
    · exfalso
      have hFp : F ∣ p + 1 := Nat.dvd_of_mod_eq_zero hp2
      have hFq : F ∣ q + 1 := Nat.dvd_of_mod_eq_zero hq2
      rcases hFp with ⟨a, ha⟩; rcases hFq with ⟨b, hb⟩
      have ha1 : 1 ≤ a := by nlinarith
      have hb1 : 1 ≤ b := by nlinarith
      have hNmod : N % F = 1 := by
        have hle1 : a ≤ a * b * F := by nlinarith
        have hsum_le : a + b ≤ a * b * F := by nlinarith
        have hle2 : b ≤ a * b * F - a := by omega
        have hpz : (p : ℤ) = (F : ℤ) * a - 1 := by omega
        have hqz : (q : ℤ) = (F : ℤ) * b - 1 := by omega
        have hz : (N : ℤ) = 1 + (F : ℤ) * ((a : ℤ) * b * F - a - b) := by
          rw [hNq]; push_cast; rw [hpz, hqz]; ring
        have hsub : ((a * b * F - a - b : ℕ) : ℤ) = (a : ℤ) * b * F - a - b := by
          rw [Nat.cast_sub hle2, Nat.cast_sub hle1]; push_cast; ring
        have hNeq_z : (N : ℤ) = ((1 + F * (a * b * F - a - b) : ℕ) : ℤ) := by
          rw [Nat.cast_add, Nat.cast_mul, hsub]; exact hz
        have hNeq : N = 1 + F * (a * b * F - a - b) := by exact_mod_cast hNeq_z
        rw [hNeq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hN1mod : (N + 1) % F = 0 := Nat.mod_eq_zero_of_dvd hFN1
      have h2mod : (N + 1) % F = 2 := by
        rw [Nat.add_mod, hNmod, Nat.mod_eq_of_lt (by omega : 1 < F), Nat.mod_eq_of_lt hF2]
      omega
  rcases hpair with ⟨u, v, hu1, hv1, huv, hu_mod, hv_mod⟩
  set a := u / F
  have hu_eq : u = a * F + 1 := by
    have h1 := Nat.div_add_mod u F
    rw [hu_mod, mul_comm] at h1
    exact h1.symm
  have ha_pos : 1 ≤ a := by
    by_contra ha0; push Not at ha0
    have ha_eq0 : a = 0 := Nat.lt_one_iff.mp ha0
    rw [ha_eq0, zero_mul, zero_add] at hu_eq; omega
  rcases Nat.dvd_of_mod_eq_zero hv_mod with ⟨b, hb⟩
  have hb_pos : 1 ≤ b := by
    by_contra hb0; push Not at hb0; have : b = 0 := by omega
    rw [this, mul_zero] at hb; omega
  have hv_eq : v + 1 = b * F := by rw [mul_comm] at hb; exact hb
  have ha_lt : a < F := by
    by_contra hge; push Not at hge
    have h1 : F * F + 1 ≤ u := by
      have := Nat.mul_le_mul_right F hge; omega
    have h2 : F - 1 ≤ v := by
      have : F ≤ b * F := Nat.le_mul_of_pos_left F hb_pos; omega
    have : (F * F + 1) * (F - 1) ≤ u * v := Nat.mul_le_mul h1 h2
    rw [mul_comm (F * F + 1) (F - 1)] at this
    omega
  have hb_lt : b < F := by
    by_contra hge; push Not at hge
    have h1 : F + 1 ≤ u := by
      have : F ≤ a * F := Nat.le_mul_of_pos_left F ha_pos; omega
    have h2 : F * F - 1 ≤ v := by
      have := Nat.mul_le_mul_right F hge; omega
    have h3 : (F - 1) * (F * F + 1) ≤ (F + 1) * (F * F - 1) := by
      have hF1 : 1 ≤ F := by omega
      have hFF : 1 ≤ F * F := by nlinarith
      have hz : ((F - 1 : ℕ) : ℤ) * (F * F + 1) ≤ (F + 1 : ℤ) * ((F * F - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hF1, Nat.cast_sub hFF]; push_cast; nlinarith
      exact_mod_cast hz
    have h4 : (F + 1) * (F * F - 1) ≤ u * v := Nat.mul_le_mul h1 h2
    omega
  dsimp only at hnsq
  set R := (N + 1) / F
  have hR_mul : R * F = N + 1 := Nat.div_mul_cancel hFN1
  by_cases hab : a ≤ b
  · have hR_eq : R = a * b * F + (b - a) := by
      have h1 : (R : ℤ) * F = ((a * b * F + (b - a) : ℕ) : ℤ) * F := by
        have hN_z : (N : ℤ) = (u : ℤ) * v := by exact_mod_cast huv.symm
        have huz : (u : ℤ) = (a : ℤ) * F + 1 := by exact_mod_cast hu_eq
        have hvz : (v : ℤ) = (b : ℤ) * F - 1 := by
          have : (v : ℤ) + 1 = (b : ℤ) * F := by exact_mod_cast hv_eq
          linarith
        have hRz : (R : ℤ) * F = (N : ℤ) + 1 := by exact_mod_cast hR_mul
        rw [Nat.cast_add, Nat.cast_sub hab]; push_cast
        linear_combination hRz + hN_z + huz * (v : ℤ) + ((a : ℤ) * F + 1) * hvz
      have hFne : (F : ℤ) ≠ 0 := by positivity
      exact_mod_cast mul_right_cancel₀ hFne h1
    have hba_lt : b - a < F := by omega
    have hs_eq : R / F = a * b := by
      rw [hR_eq, show a * b * F + (b - a) = (b - a) + F * (a * b) by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hba_lt, zero_add]
    have hr_eq : R % F = b - a := by
      rw [hR_eq, show a * b * F + (b - a) = (b - a) + F * (a * b) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hba_lt]
    rw [hs_eq, hr_eq] at hnsq
    have hsq : (a + b) * (a + b) = (b - a) * (b - a) + 4 * (a * b) := by
      have hz : ((a + b) * (a + b) : ℤ) = ((b - a : ℕ) : ℤ) * ((b - a : ℕ) : ℤ) + 4 * ((a : ℤ) * b) := by
        rw [Nat.cast_sub hab]; ring
      exact_mod_cast hz
    exact not_sq_of_between hnsq.1.1 hnsq.1.2 (a + b) hsq
  · have hba : b < a := by omega
    have hab1 : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hR_eq : R = (a * b - 1) * F + (F + b - a) := by
      have h1 : (R : ℤ) * F = (((a * b - 1) * F + (F + b - a) : ℕ) : ℤ) * F := by
        have hN_z : (N : ℤ) = (u : ℤ) * v := by exact_mod_cast huv.symm
        have huz : (u : ℤ) = (a : ℤ) * F + 1 := by exact_mod_cast hu_eq
        have hvz : (v : ℤ) = (b : ℤ) * F - 1 := by
          have : (v : ℤ) + 1 = (b : ℤ) * F := by exact_mod_cast hv_eq
          linarith
        have hRz : (R : ℤ) * F = (N : ℤ) + 1 := by exact_mod_cast hR_mul
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hab1, Nat.cast_sub (show a ≤ F + b by omega)]
        push_cast
        linear_combination hRz + hN_z + huz * (v : ℤ) + ((a : ℤ) * F + 1) * hvz
      have hFne : (F : ℤ) ≠ 0 := by positivity
      exact_mod_cast mul_right_cancel₀ hFne h1
    have hrem_lt : F + b - a < F := by omega
    have hs_eq : R / F = a * b - 1 := by
      rw [hR_eq, show (a * b - 1) * F + (F + b - a) = (F + b - a) + F * (a * b - 1) by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrem_lt, zero_add]
    have hr_eq : R % F = F + b - a := by
      rw [hR_eq, show (a * b - 1) * F + (F + b - a) = (F + b - a) + F * (a * b - 1) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
    rw [hs_eq, hr_eq] at hnsq
    have hFsub : F - (F + b - a) = a - b := by omega
    have hs1 : a * b - 1 + 1 = a * b := by omega
    rw [hFsub, hs1] at hnsq
    have hsq : (a + b) * (a + b) = (a - b) * (a - b) + 4 * (a * b) := by
      have hz : ((a + b) * (a + b) : ℤ) = ((a - b : ℕ) : ℤ) * ((a - b : ℕ) : ℤ) + 4 * ((a : ℤ) * b) := by
        rw [Nat.cast_sub (show b ≤ a by omega)]; ring
      exact_mod_cast hz
    exact not_sq_of_between hnsq.2.1 hnsq.2.2 (a + b) hsq

lemma prime_of_comb {N F1 F2 M r0 fuel d invD : ℕ}
    (hN_odd : N % 2 = 1) (hN1 : 1 < N) (hF1_pos : 0 < F1)
    (hM_eq : ∀ x : ℤ, (F1 : ℤ) ∣ x → (F2 : ℤ) ∣ x → (M : ℤ) ∣ x)
    (hM2 : N < M * M)
    (hinvD : (d * invD) % N = 1)
    (L1 : List (ℕ × ℕ × ℕ × ℕ)) (hF1_eq : prodFList L1 1 = F1)
    (hfuel : div256Zero fuel (N - 1) = true)
    (hprimes1 : ∀ x ∈ L1, Nat.Prime x.1)
    (hchk1 : checkPockList N fuel L1 0 1 = true)
    (L2 : List MorrItem) (hF2_eq : prodMorrList L2 1 = F2)
    (hprimes2 : ∀ it ∈ L2, Nat.Prime it.q)
    (hchk2 : checkMorrList N d L2 0 1 = true)
    (hr0 : (2 < Nat.gcd F1 F2) ∨
      (r0 < M ∧ r0 % F1 = 1 % F1 ∧ (r0 + 1) % F2 = 0 ∧ (r0 ≤ 1 ∨ N % r0 ≠ 0))) :
    Nat.Prime N := by
  have hdvd1 : ∀ p, Nat.Prime p → p ∣ N → F1 ∣ p - 1 := by
    intro p hp hpN; rw [← hF1_eq]
    exact checkPockList_dvd_pred hN1 hfuel L1 0 1 hprimes1 (fun _ _ _ => one_dvd _)
      (fun _ _ => Nat.coprime_one_left _) hchk1 p hp hpN
  have hdvd2 : ∀ p, Nat.Prime p → p ∣ N → F2 ∣ p - 1 ∨ F2 ∣ p + 1 := by
    intro p hp hpN
    have h := checkMorrList_dvd_pm hN_odd hN1 hinvD L2 0 1 hprimes2
      (fun _ _ _ => ⟨fun _ => one_dvd _, fun _ => one_dvd _⟩)
      (fun _ _ => Nat.coprime_one_left _) hchk2 p hp hpN
    rw [hF2_eq] at h
    by_cases hs : IsSquare (d : ZMod p)
    · exact Or.inl (h.1 hs)
    · exact Or.inr (h.2 hs)
  by_contra hcomp
  set p := N.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hsq : p * p ≤ N := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hcomp
  have hp_lt_M : p < M := by nlinarith
  have h1 : F1 ∣ p - 1 := hdvd1 p hp (Nat.minFac_dvd N)
  rcases hdvd2 p hp (Nat.minFac_dvd N) with h2 | h2
  · have hM_p1 : (M : ℤ) ∣ ((p - 1 : ℕ) : ℤ) :=
      hM_eq _ (Int.ofNat_dvd.mpr h1) (Int.ofNat_dvd.mpr h2)
    have hM_nat : M ∣ p - 1 := Int.ofNat_dvd.mp hM_p1
    have : M ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hM_nat
    omega
  · rcases hr0 with hg2 | ⟨hr0_lt, hr0_1, hr0_2, hr0_ndvd⟩
    · have hg_dvd1 : Nat.gcd F1 F2 ∣ p - 1 := dvd_trans (Nat.gcd_dvd_left F1 F2) h1
      have hg_dvd2 : Nat.gcd F1 F2 ∣ p + 1 := dvd_trans (Nat.gcd_dvd_right F1 F2) h2
      have hg_dvd_two : Nat.gcd F1 F2 ∣ 2 := by
        have hsub := Nat.dvd_sub hg_dvd2 hg_dvd1
        have hp1 := hp.one_le
        rwa [show p + 1 - (p - 1) = 2 by omega] at hsub
      have := Nat.le_of_dvd (by norm_num) hg_dvd_two
      omega
    · have hF1_diff : (F1 : ℤ) ∣ (p : ℤ) - (r0 : ℤ) := by
        rcases h1 with ⟨a, ha⟩
        have hr1 : r0 = F1 * (r0 / F1) + 1 % F1 := by
          have hdiv := Nat.div_add_mod r0 F1; rw [hr0_1] at hdiv; exact hdiv.symm
        by_cases hF1_eq1 : F1 = 1
        · rw [hF1_eq1]; exact one_dvd _
        · have h1m : 1 % F1 = 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1m] at hr1
          refine ⟨(a : ℤ) - (r0 / F1 : ℕ), ?_⟩
          have hpz : (p : ℤ) - 1 = (F1 : ℤ) * a := by
            have hp1 := hp.one_le
            have : ((p - 1 : ℕ) : ℤ) = (F1 : ℤ) * a := by exact_mod_cast ha
            rwa [Nat.cast_sub hp1, Nat.cast_one] at this
          have hr0z : (r0 : ℤ) = (F1 : ℤ) * (r0 / F1 : ℕ) + 1 := by exact_mod_cast hr1
          linarith
      have hF2_diff : (F2 : ℤ) ∣ (p : ℤ) - (r0 : ℤ) := by
        rcases h2 with ⟨a, ha⟩
        rcases Nat.dvd_of_mod_eq_zero hr0_2 with ⟨b, hb⟩
        refine ⟨(a : ℤ) - (b : ℤ), ?_⟩
        have hpz : (p : ℤ) + 1 = (F2 : ℤ) * a := by exact_mod_cast ha
        have hr0z : (r0 : ℤ) + 1 = (F2 : ℤ) * b := by exact_mod_cast hb
        linarith
      have hM_diff : (M : ℤ) ∣ (p : ℤ) - (r0 : ℤ) := hM_eq _ hF1_diff hF2_diff
      rcases hM_diff with ⟨k, hk⟩
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      have hpr0 : p = r0 := by omega
      rw [← hpr0] at hr0_ndvd
      rcases hr0_ndvd with hle1 | hndvd
      · have := hp.two_le; omega
      · exact hndvd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd N))

lemma bezout_lcm_dvd {F1 F2 M g a1 a2 u v : ℕ}
    (h1 : F1 = g * a1) (h2 : F2 = g * a2) (hM : M = g * a1 * a2)
    (hbez : u * a1 = 1 + v * a2 ∨ v * a2 = 1 + u * a1)
    {x : ℤ} (hx1 : (F1 : ℤ) ∣ x) (hx2 : (F2 : ℤ) ∣ x) : (M : ℤ) ∣ x := by
  rcases hx1 with ⟨k1, hk1⟩
  rcases hx2 with ⟨k2, hk2⟩
  have h1z : (F1 : ℤ) = (g : ℤ) * a1 := by exact_mod_cast h1
  have h2z : (F2 : ℤ) = (g : ℤ) * a2 := by exact_mod_cast h2
  have hMz : (M : ℤ) = (g : ℤ) * a1 * a2 := by exact_mod_cast hM
  rw [h1z] at hk1; rw [h2z] at hk2; rw [hMz]
  rcases hbez with hb | hb
  · have hbz : (u : ℤ) * a1 = 1 + (v : ℤ) * a2 := by exact_mod_cast hb
    refine ⟨(u : ℤ) * k2 - (v : ℤ) * k1, ?_⟩
    linear_combination (u : ℤ) * a1 * hk2 - (v : ℤ) * a2 * hk1 - x * hbz
  · have hbz : (v : ℤ) * a2 = 1 + (u : ℤ) * a1 := by exact_mod_cast hb
    refine ⟨(v : ℤ) * k1 - (u : ℤ) * k2, ?_⟩
    linear_combination (v : ℤ) * a2 * hk1 - (u : ℤ) * a1 * hk2 - x * hbz

lemma wcP {n b P : ℕ} (hn : 1 ≤ n) (hb : 2 ≤ b)
    (tbl : List (ℕ × ℕ)) (hchk : checkDivTbl n b tbl = true)
    (hval : lookupVal tbl n = P) (hp : Nat.Prime P) :
    ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic n b (b - 1 : ℕ)) := by
  refine ⟨b, hb, ?_⟩
  rw [homCyclotomic_eq_of_checkDivTbl hn hb hchk, hval]
  exact Int.prime_iff_natAbs_prime.mpr (by simpa using hp)

lemma ltB {a b : ℕ} (h : Nat.blt a b = true) : a < b := nblt_true.mp h
lemma ne_of_nbeq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := nbeq_false.mp h


-- ### 6. Verified primality certificate DAG and witnesses for `2 ≤ n ≤ 100`

abbrev v0 := 2147483647
abbrev v1 := 4432676798593
abbrev v2 := 0x1712b2211db137d
abbrev v3 := 0x8112264cd9bb77f
abbrev v4 := 0x924924936db6db7
abbrev v5 := 0xacb556e95bd6a13
abbrev v6 := 0x1fffffffffffffff
abbrev v7 := 0x6f8a85ce90f29995
abbrev v8 := 0x84214a52b5ad7bdf
abbrev v9 := 0xfd75be0ee21e3e81
abbrev v10 := 0x11fa8f17e9a2c86ed
abbrev v11 := 0x2298b3e9a22af1503
abbrev v12 := 0x924a091ab084f55535
abbrev v13 := 0xc200567a5e7e7bb9371
abbrev v14 := 0xdc803f9df9ffabc35c1
abbrev v15 := 0x2ab77a7b3df126db6b251
abbrev v16 := 0x10088fda471e0b00a70633
abbrev v17 := 0x1ea15c1289d75db7f8521d
abbrev v18 := 0xa3d71d755be651907970e1
abbrev v19 := 0x1ffffffffffffffffffffff
abbrev v20 := 0x4ed341381b8220464f10e15
abbrev v21 := 0x916d594283f6d4563f1abc5
abbrev v22 := 0x2da861a4e7a48d54dba0a73b
abbrev v23 := 0xe592b7b0c643c7196d9ccd05d
abbrev v24 := 0x2c56d4af8f7932278c797ebd01
abbrev v25 := 0x588f535acdc49a2d26f39edbc6d
abbrev v26 := 0x1001bc0e5b8f7df55a2101f51299
abbrev v27 := 0x89166605f474ae50210e9c4b41c47
abbrev v28 := 0x142354509f759356b1badfdb70d833
abbrev v29 := 0x21018212063a093d9038c80cbfb067
abbrev v30 := 0x1e34fe78ef305d020a984fc929444c9
abbrev v31 := 0x6566820496ff88df2ea0640fc8735e1
abbrev v32 := 0x43259f6b4726e5787c7d640adfa0912ae3
abbrev v33 := 0x3c8202e7e6c4793680f750630ad87e72ce1
abbrev v34 := 0x4ba8080ac9c8602e8d23bf32caa28f071875
abbrev v35 := 0x65f9c39565bd38e65683c7994e681b4098de5
abbrev v36 := 0x2aed90d7096014fca4ceaa149bba3b89b5adab1
abbrev v37 := 0x64e9f7baad03d679233329e3094c07e9ceec66871
abbrev v38 := 0x6cb0b44cfa4943eb8a8c06e36b1680e4083a666e
abbrev v39 := 0x5d2dbe2c99249f24c71456b10d986ce64cf7b7646
abbrev v40 := 0x52cef1815f60c3b41d6d487d8edb396d3c9f1f2f
abbrev v41 := 0x1dd2059307fdc841f3239630196ca692bb9fbb453
abbrev v42 := 0x23dcf541e97ab392723c408c2f319c72f6b998e17
abbrev v43 := 0x2718491da6c9eb93aaf0c6267f81a0bab77291e38
abbrev v44 := 0x21b94bc4f73da76d9c0fc8944c8a7474de2f29273
abbrev v45 := 0x17afbceacbbff6c49335ddb1325d79bcddf44c6b9
abbrev v46 := 0x464eadfd80cd61cd2323578559faa3d0b8c14b0f8
abbrev v47 := 0x92b69afc4c8d4d71eec822e8c430297a080c7bd9
abbrev v48 := 0x502906532d42e99a9accff517b7ae908739513d0f
abbrev v49 := 0x1ff5805576d3db73dade5dc2179c0f8827a425bac
abbrev v50 := 0x4887f3adb4c5a888650379447617b5076863bd611
abbrev v51 := 0x524e9a4bab90afd55aaf376a2deb7573c3d0e13fc
abbrev v52 := 0x64e9f7baad03d679233329e3094c07e9ceec66870
abbrev v53 := 0x3274fbdd5681eb3c919994f184a603f4e77633438
abbrev v54 := 0x4b0b9d6d6cdae8537c497a30af0c7d23482736267
abbrev v55 := 0x64e9f7baad03d679233329e3094c07e9ceec6686f
abbrev v56 := 0x383782cef7439b0a8da065a288de94c7cd470cfba
abbrev v57 := 0x2a7af065a89456d955d4fca510dd518648ccaacf5
abbrev v58 := 0x13c8506fa0b42371b1a18cbbe4293ecb851ce92d1
abbrev v59 := 0x6277ba053d7e2d2b5ce95de25f6818f7e69c44730
abbrev v60 := 0x508690b87d540e4fe40b31914a9be51b93eecf908
abbrev v61 := 0x4c6d50a76bb0b0f0cece64dc3cfcc7ee7861f2778
abbrev v62 := 0x5b8d6bddcd59bd7714c6e1ef1c693ba08aa44d0b
abbrev v63 := 0x54e2bbfd91d5f9d0fc9f77251aa39374297adb0ed
abbrev v64 := 0x33bcfd1654e342fe55c51bd90e1e38b75f895ca54
abbrev v65 := 0xd084cf680d25b62266ea2458d8a1f0b33330e4d6
abbrev v66 := 0x5ce270e0fbc59301902e1b17f469f42f00714fca
abbrev v67 := 0x5cb7b01fd96e2f77342fc992b3f6b05e08dbadc5a
abbrev v68 := 0x356e123baf19175b08d0cf2854b54606e1c428ddb
abbrev v69 := 0x4af526ce7b3046035fc159a15e6cc8fd19cdc952c
abbrev v70 := 0x61e65683035f8d4a1c6e77712b4aad714028e5e1a
abbrev v71 := 0x51f43efac82c7d416f8e02115bf9a5160681b72b9
abbrev v72 := 0x64938ebb9c992eef1e459947d0011675ccf00f361
abbrev v73 := 0x43f50b7ed3c633855bc1b454636aa3ee05a647e4d
abbrev v74 := 0xfedf8f8719bc7840bf63a337616b18dbb7f4b3195
abbrev v75 := 0x42ef8c8d67d2deab082aec138ea7a1ee4c70a72171
abbrev v76 := 0x10c68b1486f869fc52ec3b127a82062e00085b7b93a1
abbrev v77 := 0x3b2b072e65896d599311dff1955d33df2596ba176e85
abbrev v78 := 0x5c03083e629c3e339b61a4c97ec1333849024292f183d7
abbrev v79 := 0x5de0b86d7655f6923646a3069b150092e131ed4d6bc3f9
abbrev v80 := 0x110fecfa6b81e308c75d9fa72acd5b7c456bddfa3b2b1b57
abbrev v81 := 0x124ca9c4c1927adb68a77548690bbbbc74528d643708b0a8b9
abbrev v82 := 0x2d8b0a4a9ac6524bb383c6e61211f50747daf2da4c52bfd88ec2f
abbrev v83 := 0x8b664bad1e2b6efa1899c714f984337572d6a1c2945c08e18cfc
abbrev v84 := 0x1ff8e06e858bb969ebaae45d94c9e5c447a933bbe66526e79fac7
abbrev v85 := 0x5dd2fa7c6d4168f97bb96393af8781f551fcdfe52d59d2c3c70bc3
abbrev v86 := 0xb7f0fe659d584d93c29c3feca4e9671b5d84c7bdda4b0bbb5ba747
abbrev v87 := 0x1fffc90321960f9bf1a4fed7037e55e12d3f16e409d57001dbd3c56a01c9
abbrev v88 := 0x12fa71b9f88527b9761b04bd60c7e29553e1ebc186bb049d9d675fda1225
abbrev v89 := 0xb726be967fbcdc301cb813f733c9cdb45242a60faf81dc1ba8358c0c3ae
abbrev v90 := 0x67c4494228d76b9f530712afdd9bda3fe1e3e1ae604d90f66c356bbcd8c9
abbrev v91 := 0x12021d03d375836242f33d43c60b531cd008e4ccb08352f88c8e71b4879fca7f08b3
abbrev v92 := 0xc3dea6744d8f915aeff72696efd9010e118515da4066828c4ab1459b88516a16579e3
abbrev v93 := 0x1071c733eea5cf10ba2c7c6836ef24118b346a5eeb87d786229d16f59d8b4f551cc273f168f
abbrev v94 := 0x15f3353d9e6b160ff2d83e49e8573a3ef33b494649145afe1c61013690b85eccdb7d167bd
abbrev v95 := 0xbe4834ab2ed364e7319988c10add4dc53fdd6d9171b323f5d507fb2d335403b450a7c01ec0
abbrev v96 := 0x159e403eab44228f16688135f1120f9989c0614265b22e99ff20c7097ca05bc2ea70695cefa42b77e6e1c1
abbrev v97 := 0x690f0ae3ea810e5427bdec6bbdcdb62091ddaf632ea535c890ea630a910c785876cd3aec9d603aaebb368
abbrev v98 := 0xfbe015e4cee944d11a821bd6632bd43d5113bfa76287ac6af3dee4d64e51786ee46a64be63121872e786f
abbrev v99 := 0x4b5367da5cc1686a92142237f3faee5afbfa52e35a58da6094f635850e3ebfbb28dfaf1fd3000775c87a9c7b
abbrev v100 := 0x116dd06c1f5b00fd7784cba88c76734462e281fae196837d53ba860d35dc81efd52e9d87b6ffb952d7a32803
abbrev v101 := 0x1c345278967e8e24b7c68a6d41ca3f5e8fdfe0412f00f90e2cdf2835b5210c63f77c187ccc0a49de4576916
abbrev v102 := 0x2fefde759d6222b448dfed2dda0ddf33ed6b4bbc35320fbe37db257f5c486f8a4f6121fa7fdd979b7107b33d1
abbrev v103 := 0x42b1e79881ecb5d970857682938dbc1bb9a0695ee5d658af9ba0342ba1c8f43addbecb19bd07c7cd22d30fa5
abbrev v104 := 0x10ac79e6207b2d765c215da0a4e36f06ee681a57b975962be6e80d0ae8723d0eb76fb2c66f41f1f348b4c3e8c
abbrev v105 := 0x2fefde759d6222b448dfed2dda0ddf33ed6b4bbc35320fbe37db257f5c486f8a4f6121fa7fdd979b7107b33d0
abbrev v106 := 0x7fd4fbe44e5b073617aa787a457a533523c8c9f5e33029fb3f9db953a0c12970d3adaff154f994492d69ddf7
abbrev v107 := 0x7fd4fbe44e5b073617aa787a457a533523c8c9f5e33029fb3f9db953a0c12970d3adaff154f994492d69ddf8
abbrev v108 := 0x1d4b79b9a74a31a7101710f15a96b31182de039daebb099ee93ecfcdd4d6eed485d7cda74e23dca61a6842de5
abbrev v109 := 0x2d4619363115928dd30c6000a345fd7827571cdc6b210ede513286f848ef1402a04d83a578c30f2f40157e9d4
abbrev v110 := 0x2b8118c6a8aa4cd22fc10d89331b7742a41729f4a647f61b04e1e3027689e8b6489dce700ee776676b1cb68dc
abbrev v111 := 0x2cbb2fbcbdbf37bea8321d56eb542242634724dfa0c12e7580426693061f26bc2e9a2696519a6e22a5f26fee
abbrev v112 := 0x1b55e976753d942b8668f2c1c92205630a0358749e40a49a73d585287d66bfba0920e18d39795cc4a5a49da38
abbrev v113 := 0x255ba88cf4e927b6d95a762da6ebe78555689362e589dfaa61dd8fc659700e26776ea79a62132fa5824d696ea
abbrev v114 := 0x1a71c783d2c748a8ada12516f5388887b5a26820459be441a006ba21007d923350db05b89e604e666da4c8107
abbrev v115 := 0x2554ccd8cc324a2c16ec42317a861ebe9cdc249ed0b6659ef6817cc5413d388f9afaa6b68bd12c6177513b8a1
abbrev v116 := 0x203edaa63c0d7f6212085dd03cbf25c19cfa7cb9d07df7fd228f1dc73bb1adf66971cb8b070bf4eec1285d169
abbrev v117 := 0x1b894885de7eda4137a0ee20a681fff4b9ed77f6b3ee19cf4912a2d02711bdb60aaae914c480e987f02d806ff
abbrev v118 := 0x11c81616b70ae566e7e6565fc61be9a6234dd0dec34d4dd5c857ecb2d32f14b2041836256e1ff9bb5cb3eb69e
abbrev v119 := 0x4aa9c8cded4eca0aada194255479decdf7994bd782d4755c981fd350f9c4bb7b4b8836b1d8c0237eb5d3ebde
abbrev v120 := 0x179ce5cab8448b922adbb2be6c3ac363a6b6f8ee34e2da2a0130b22db28ea84f56cf4fc9a6f41fdc5968f3413
abbrev v121 := 0x9c8843c22738110170c339ef3fb397594c5c247bc52164680dc7afdbeab02fc10f57e8042a2347f9be097ad3
abbrev v122 := 0x1410d7d5ee0f22e2c88335b2ab609a8122951601a2fa15c47e899195854ba6df0159260d915d8da398286337e
abbrev v123 := 0x52f257ff3f3a3f411e07ef283ebe00a5345e4e39eb207974e29b658ab17d6b0e81d3f938731cd3eee659e5c9
abbrev v124 := 0x4e15f49c06e2aa4e6bb38344006c135ef28b1030e3a44c599af8e8a08d708dd5ff6c2fa4b394dc65abc8fada
abbrev v125 := 0x1063a3c8638ac424a369cc9c8c524470c97bbb4cca1bfc600165db3fb86e63967247c45a7340433831adcaaec
abbrev v126 := 0xce091568f56136c3353d563a0755f69e07cfa5358b4e8650354139e39c76763ec0a05147181b3a8acbce6aa7
abbrev v127 := 0x33bdc92a24ef14f8f2bf51a3bf9daa09b02e949ecc71aa462911e1636f36bf812328b0bc543225024fbd88d9
abbrev v128 := 0x229b860a73e3c33767d453bf28860685d382699cbc82d844ca8b04e8e6c7c49f6aa739264c8ae55a1b1f233b0
abbrev v129 := 0x38bf41aa44de5c1b4eaba2f73c5f9ae3c03c7b4c074429877b2366507c1bd495971dcf0a03ef1bc7d58442eb
abbrev v130 := 0x1f0510fc05707a664852d23aeeadce676bed8c7e08d32858b7600ef43531e178552260236a70befd963b401e5
abbrev v131 := 0x253ffbccc65834b849110aae2b82385c4685975375eb0f1d3ba7c07f811429851783571f520be33e467d3f712
abbrev v132 := 0xa7d4d266fb78626342a910f58b55c9fa7163971d19742dbbe45e747314d195e91926deb973a5affa9db7450c
abbrev v133 := 0x115dca4c4700922b0f292b3e3c1f9777a7cd54c6efedf4dc144e4aabd091197129290f126d648011635fdc45a
abbrev v134 := 0x889ae93295b2bf93295683ccdae8034f773023319717271f192618de36dd28272d214fff5da2c7c37a843591
abbrev v135 := 0x7809a972b938d398245e1780a2f46dc83cf27c82a540ad4c773c4a4dac2f27940f5b5dbcdff2bd308b04798d
abbrev v136 := 0x21224584a170f315b344c9f9ab393b8655bac3f82188ad3dd286d4246a525ebb9aee58cf8d17e68e26e2cba12
abbrev v137 := 0x16ca0bdc7064caee32ad57f38a50f4a3d8ae85a98e2a0d19cba24fba5beb2360cde26da3b80026cb192e5afbc
abbrev v138 := 0x1a11ed1a7860ca162d52542076bf5b4e2ce1c243eaae0c472ec0d593dfa8e371c30e4b0ed379eaf96a3aabb98
abbrev v139 := 0xeb8b0807639c41d5f2d1b85eacad384965450ab8a90d8a8c1837253f322c1854b2545eb89671a145933e36b1
abbrev v140 := 0x14ad881531e3281c859850790713046226bebad94cb2e282a3516a641e751bf75bb954372ab19a188f38fcee4
abbrev v141 := 0x2cfca7374654fd2e8033e8c5d1c35f48b3d11fa23a8a91385839efd6b47bbda6e2b394007d583336e19e34f6c
abbrev v142 := 0x7c82a1737c7da1e9ccb862d5bab5d8b3128b40e95de57f355491f570d742bc50a5b7bdd53d4f8c297e018a5c
abbrev v143 := 0x151e3848c9230778c38e2374b668e2e3b69ac08a4fd23309e8ccf015697813279bc2c6e0e73a7f9bfce1ad6c9
abbrev v144 := 0x68c4e28e0f74e2e2a17a138c1e2c17c4195335c4617aefd8a8da4a0d9aed5b48a31b58a567a8cac01cc4b805
abbrev v145 := 0x14812c7f37c9ec3e03ebcac902c73c9b24c9f0bbceb609160f72741a6c1f55f3403f1e6bcfe4e83173835958e
abbrev v146 := 0x6bf71d5eae7b0c02cac4054fa88ef7f61a9f65d85f942038ad5009e7fd48070e5b68cd75c1a1e0eba54cc43
abbrev v147 := 0x1cfa7c4f07470dbbc0f7e61bd4c7d3955cf14568386e7beba5fb8fc39bff2d64ddd27d0dd28a53881dd9eb61
abbrev v148 := 0xb0042aeb53bcbd4c3fa1f9cb21f44bd1545eb4d31d8546f255451eeae22de218a7e4cee73181ab0e273905fb
abbrev v149 := 0x2da92d51f77c0ac31f9e3e59af169c85526d27a06ffa820b230cd83e64e66e3b8c06238d1146735f5b83034f0
abbrev v150 := 0x9cdbe53b886f571fb3f60dcdda22c78712b0f39fdac9c1663cc8abe04a279008b4bba78c0837bec335ef0960
abbrev v151 := 0x6c6f78dcd72231bc175f0391bcdf08a41df8626124a6d22397ee96426d1b092ad89e2b93244a1fac27e3ae56
abbrev v152 := 0x5cf004e9a5be677ceb44649452d24eac0c806e73286782c0d4475cd9b22d3e43f23f679cc72ae0224ab9187b
abbrev v153 := 0x235d1db33f482e354826c92563c41a24dff5aa4f8e10077302f06d08129e23738988f9b8acac49877e2d4aa37
abbrev v154 := 0x238de5dc8784023caa6b65d6a0b76d6969e1f068649caea79a7347483d35dba38e10261857c4c4aa70a5f9c51
abbrev v155 := 0x1fc47c756f55736c97c24fb2c8554d8512effc094221f6e547c2153aef9d95a2894a4fe263d5634e82b810f7f
abbrev v156 := 0x62839c41fb2650b2118af6646ad57deb0906fec3b308803a31e2cad68e356a24cd3d09481bcfaa565d0aae
abbrev v157 := 0x19845dcc15cbac7337da5cbb7274c082be1073812a77ccf113455da52625d7381e3ff5e034c93b610a5af7938
abbrev v158 := 0x2ba59cdd95c9ebf4336d4ba5772b91eaf6a6e240096ce1e5f9d19b386e0e01ff0d7d37747d95b122386620421
abbrev v159 := 0x7227d83bd4845c999275bcd93d9ed37ca39150861c59d8190af538c818a1292cb77cd38de435350dcc57f9e5
abbrev v160 := 0x2446c12f6fcbad987af1bc449f7eb490de724b35802558d64382ef0f596d6c8d74952c111b2707f566effc80ccff
abbrev v161 := 0x2377e2ace78745993a903bb6f58cf7adb53a76a5a69fa090a2324f798d804f138b1aebacfaa82e9fe2951a088f00ca6e3169af
abbrev v162 := 0x72b19d5a416488e3b1722e5a0968032c5f5be468a1bb2925d09e3e4430a55f90c19a8d5d5bae88a06ca46f81b94b1ef5afec795f77256279
abbrev v163 := 0xf08b45e147f42a0b4f03432314908f8db486f3a1e810bf4eb0f6ac28e5728d6e139331d61b7daf59b8dfeb27c23a28035268faaee8275deae7
abbrev v164 := 0xf08b45e147f42a0b4f03432314908f8db486f3a1e810bf4eb0f6ac28e5728d6e139331d61b7daf59b8dfeb27c23a28035268faaee8275deae5
abbrev v165 := 0xf08b45e147f42a0b4f03432314908f8db486f3a1e810bf4eb0f6ac28e5728d6e139331d61b7daf59b8dfeb27c23a28035268faaee8275deae6
abbrev v166 := 0x7f556d49ce5a4c5459ccab7d3b72565d98b71aca6bb2d7c33d7313b9a8487d8cb5a7d381b3d6d023334b381f335269626f365526c84e66e601
abbrev v167 := 0x49842219637fb0fc3b7561c444d656df770e20fab5b9fded727b6aa2300d5d1eca767fa9f7797c9bedfefb54446c702e5957aa3c02b603a920
abbrev v168 := 0x58a418c1e08ecab0d44ee1cb706cd09e4e952159c5ddbfb1d063dd78e3505d7e5620a807ab6509e564d4580d31f13327a12a63864b4bf9c4ce
abbrev v169 := 0x43dbc827099457d3ed82f4bf058b4348dfc4cf44a41f7cd12f2b8677f554b693d7c81eaef5973ccfb4f30862efec75cb00d12d8cf8d25a9d8a
abbrev v170 := 0xa0594e9e558a18259c3e73c2d573626e06cc40fe07ba6f254693883dca1ef4dcbc914c43bf0f08e592ec84caec967a4833dd8fb36bdb2f392e
abbrev v171 := 0x9a9d8e89148f73122c73b532187258e6cf7be730c296ebc667fef1266c587578fa31b0867d99368929ebfba90608850a84395c52ad6475ab18
abbrev v172 := 0x10a975c2f53bec136e7c3c811a5482053a0f627adc75bc14fb452bb0ed66e6c2b9585dca94d540752824365346dc2f63610d6a1e981f3b4297
abbrev v173 := 0xd115450253eaab7ba4a66e0a451e5e0072b3fac7fa67107de45f2e265ac4e23e6c0074dc0031fab634e6a38a47729245be5124b97f4887cdd7
abbrev v174 := 0xd580e8c48e2c4d26986e0d359c6ad01318eb4300669972e4aab0ecb9460bf47c1b3aab788f34f6e1deb142f0dda97693965a71366fcc46befd
abbrev v175 := 0xc4f8931528cc0636466081c0bc7d624c279cb891b0b0d329cc70668771e058b9a6cc521fe8a2d874f94f54b11171fba411debb04453af49160
abbrev v176 := 0x745f617abf75c654460786f310d25e46795981daf0023a77e06526e172e097b9446af1d1d62d779716608dc0804fc3bf6e4dc11aae587a7dc3
abbrev v177 := 0x68a9b0793e4d19f84dd803d962efd85699ad9d6891a14b66cae1a1faeef07c2b3369773287cc2e895bd407d60d6a6b18d7019754e68bf9faf7
abbrev v178 := 0x4c40ccf62d245f7ef8fbc26ca808ec088daa9179a92906b5ecf5fa7dcfa8a84a4072a1e3435f727952afbfcfa2d125e97cc8f9d847be4f75a4
abbrev v179 := 0x72ee36616ee6f90825066a851225c5fa58ddb8c232032eb9e51c22d6a12cd1ba16a267a9d882c1c63b88fca4b02d00b59465fee8f0e545ba19
abbrev v180 := 0xea3cf954eafa9e95157cf98562dc2827dfca3019e52e6ebcbc5fbb46965851d09efb3a2f329c1725687b56238043310ef3693b1d823bc4eaeb
abbrev v181 := 0x3ec85ae5d0592a81670078d49805dd880ec4bcf86451ce97bd74381aa7064fd416569317ab1e98214e3ca154afa4693deceec4e362ada52d7
abbrev v182 := 0xe709624b5fe3a76245502a69546e0a433dc4c82fcbea4933cdc92cb175e0c4dde63d1451b689b591771db434dd4e80167a0d3f46e611638865
abbrev v183 := 0xcb87174c57504d6fa2bf05d49248a098422af9ca67cd8e8a490577524290e0a4630d1ffbdfb16ed935a19b6a2cc81f75cc742b06d7b88f106a
abbrev v184 := 0xa60915bd9156e2cc782f41dc771ba1f82ee5ae836a08a56cc614d889043c6ffc3afe90dfaae5109d622e10bb61bc25f36906032cf5dbcabe64
abbrev v185 := 0x5e78dca8e74c5c6c191ed19d3329be8838c30fd1543f113989e61400bfe2d96fdfc7e43d745b8a89e126886fd8594e34a0430c9d51fa25d43b
abbrev v186 := 0x25ea896a2fd599bcbc7976431f6b92210cb3b2e55e1d61baa39768e62f133a52495f9f2dc229c4d9fba6a8857c4a10fa31db140a5ed01c008a
abbrev v187 := 0x707f7b8a6ad37d4c783ab4dbe03470282658d6c8798ca6c64c104207b051341344b8aa36e5b62f98af4e2d9c7164eaa0bb9de262dd7c071086
abbrev v188 := 0x21339fb3ac852abaa9ec16c1e975b3bfed30627567b2fe16e4b517bc0f5ed03c748405c432889487c48b1ef2ff975ec983d025bd671faaf593
abbrev v189 := 0x443987c5e4c2fbfe168b1a6c4e46f5a392e6de6bd2c5a3ce83ff29a1d4e8f796ef42d70a5ceb08962034f9803d3b81e6a67198ea338edf86f1
abbrev v190 := 0xa0ca139c0bbec9edc34ebe170b3421047871b8c482395be62d1208b7a14005db83cfa919826769233603f8c2c93a7931e94566f30a017552a
abbrev v191 := 0x8782b607a17d20a97999ea119edff293fb2a0ce9430d794c656b5012bd4ac4d15e4466c098182a701e8f47610979d3154a4c4ea5ee847f2977
abbrev v192 := 0x7505019b1a158b7d15b82a5a7a9f7ee3f739d19bbd26e4cb5fafc10c580727c137a21332a06b1d692ece063e89b4229f51ec4880512e8aa57f
abbrev v193 := 0x3e13ca8d4e6dc9bc969837eab21179a1b7ee81bf2a7ff66af7dfe1337822ec2fad153783b485a62f0d07bfcca61afadf008aad833f972bd444
abbrev v194 := 0x2d6d615ea7853e6b8bdb33003678a0ebf1b3acbc0d7949c42d01af312fc4969fbf0867ab384a23a3f31921196c684c2632b02036a360129bb0
abbrev v195 := 0xe8b4e8eb1f1ab4f43fd60ce743edeac135210dc66e8c5975b8b8033793ab2de0bc3db51152aa3dfddb9a3a614a4c4f89e6580bd2714d421353
abbrev v196 := 0xb2df79d451fddacddedc316bff2bf2127c534c624790ee8879d1cce677f5fb88ecdba4b99e73108fd820cda4f0e8e83a064914e4c994784609
abbrev v197 := 0xa1792d3877b0d68acf10f778ba124ed115f2caee75cf08196ff6e42325b0a679006c40efa1fdb826fd5fc7c25348675c6dc2a3fbbbb18b4787
abbrev v198 := 0x2bf052f4405435308a955e4a83ca66100596cd27cdcf77a1a094e7b39dc582e40cc4b99bf7700ca3e760772bb04622dd3b45730adae7049294
abbrev v199 := 0xb30f74ce2441f0c8f685f20ae33e9a84ac2fcaee860ffa1734d698883068f081884db36dd5ae1e8e4fc8a7742627af235ed9875cfe084923e5
abbrev v200 := 0x51e97f165dfee31a8627b72072e548b50c3ce20e725c1cd6689d88cd765d39bf4a7e9f001a434e83ebb3be441c4fe6da3d4ce619dfa8322842
abbrev v201 := 0x58c4812d84034baaa848c4ef2bb882031b78448c90140c84677f57e6a36eae40a0cee08e1ce465b899415ebaf85b9079a08eb34377d05b1c30
abbrev v202 := 0x4a8685c2d2e5390dec451c17973f00bd8f11e3521d0e19355ab0154fb66aa11eb77c2588a6de1a817eda025c14a09d73b64f978964f0efdcdc
abbrev v203 := 0xc2642373f17ec514dad8bc7cd1dce1e99d5218ce9405ad0edc8d7e89e2976706369e9a3c53b2f6d9ca49104c96b6d47d4dba160c9629d578aa
abbrev v204 := 0xe052155a3e331185ed0c7c4c8cf1129d1bdaaee00b4aeee3c52f8785933d1f8def7cde245e687c96d5cabfba33250dac36ac64964fc11e56f0
abbrev v205 := 0xcec87a3dac38368e7ea49cd24b12f169b2b6727d7c795bb82a562b3e7e1492ebcbf6402f61086fad3818ec4819111f54f410ce01fe987c1acf
abbrev v206 := 0xa9caa5b940538eb1bcce0cb6c8cbad38e519528f62efbff493dc77801747461f11d7a833949a6570dcd7cdb2e8c31719e954cc27eccb7b1d21
abbrev v207 := 0xe9bf6ba7d45a791d01b66f18f3293dc5a06c8aabc6f6b8e4b7793d3030c2320f66e7b1149d988deb8b31f2c27967266579b2944804024f01ed
abbrev v208 := 0x506f287287057708b15f039b273ae6c2eb4b246df6418fb1b97eb421a92123d6ec032e5b4d2e93ec639e187b8049c7a9570fd19fe9a18dd93a
abbrev v209 := 0xc573c407e98885ed426efb7d59ef7916d8a70061de9e6d3836e3bd11da696974d0873388975707eac38d22a8147f682fc6cf06b536d853f24c
abbrev v210 := 0xac301a72ab78c75f00175a55ea57a67411880c1998f7cb2c7b40cdf96f8999d85dff02fb54885af093e78f1a54be0df3fd9b7f125600957f1f
abbrev v211 := 0xacedcc8402051ceb052ebb6cfed18d16c242a8191b6cf8dc56b08a61982f12027b5f5678abf1b7cf0f70a6007083e4e8c62069b6f778daf074
abbrev v212 := 0x5023d0a2cffbbe5934f77ea5a8dee0b9862e8bae7eb11f7b29eb3c3b40b585b6a19a35635a07001811f34d376a877eb084c525819c998ed45d
abbrev v213 := 0xed30603a95ed5d3fec0daaed49b13cf3103071cfec7af9eaa288361d1766f050ca1ec36b0f54ca11f2ce0f52b74384df2e29e7d1639ebc4563
abbrev v214 := 0xe60015236053801b294f7990a7f6237ab33ac4f88c0c827498c6defbad3479e43bcb19fa9a38efc408f245d7ec7574746e8782f281ea2b3ef6
abbrev v215 := 0x8232166a976187601e7897baa2dff951db5ec80ed3457bccfa7d630c2fedf7bd3ff42ce0caeba2d639d196f08768eb7c32bb6ce923eb1070d8
abbrev v216 := 0x8adf90e4ed716960e4bf5707e8ea28f29b7d00c629d464f09581b8c2bca90ce41e08a9fe9c719b635b50d61d39c29a1801a4467a24fa256ad9
abbrev v217 := 0x8e65f34962f89ad0f6075704a63e27ef1d910a0f477e80466b0821477181875b930b9836cbb639f882983a8271e18656278eec2a979b400b80
abbrev v218 := 0x75c692c481fd1ed7e76eb47ff88da2c46f0406f07e57405153a34ac82f9f172b8c7cfa90d7d87054906a6fece3461725994c689321cb23fc3b
abbrev v219 := 0x29943c07f806eeadde46841170c7f7e5729e66b478da26e59944f0ec8726baaf9822785f1177330e3f434f2a0ff9444f07efa2a6fc2da693fc
abbrev v220 := 0xdcf93c87a3f4ae03bef06c8a7b121caa6b43efc26dba1ad54e6a982ef40af78474c59392ae3363e7a834948ea364f1618a1e943ab367d46589
abbrev v221 := 0x81e68da815c8ee708a0fe9c84249bee6f3430cebc5f52a8c0f6230a11c5c6c504b49add105b11e56e5957f73d1e9c51430ad33a864b9d5101c
abbrev v222 := 0xc794347f525783f7b7b2ae10482ce21859e8b0a9b8169fff39c89a8e7f1093746435d074b94731ea72bd81e1aad9d0d2328fb63fd9e6d9988d
abbrev v223 := 0x6b608e1ce54660eb409e7787cc12a405b0c5574a56571097bc0bfd000944ba34ea31c7438990f2ef9bb99e6fb3ef794729327ee4e691f47fd3
abbrev v224 := 0x1587775294072a52705d66d00c5d1d981445f11f03863f99b87f8a6f24b4fb222e15ba9c88c701820ee30803ae54d945a5707fa9b51c8a2f44
abbrev v225 := 0x1e4cc3e5b6314016e43f87d4ac8725e5e489488cdeffa1d2a28aa784d724a0c60ab8bbd850ad4014490f912fb124cae723b5b46c08c50d339f
abbrev v226 := 0x96da6faa74c6550184ea59de396e563f2c40e85b23fee3a95605a1ddb2922d0c16fb432afa956450c5bd0f53b59322daadcae3a29126062ff4
abbrev v227 := 0x6a68a02ca989262d5a1ad18654131d5ccb34603bffb963bed5b8bca3e9176ff3d811914c095157d8b347e29a8ec9f5448b2302d1d3ad5fb614
abbrev v228 := 0xc0a8cbd3f5783ca95a1bc121c15f0f348814974a42f87f865dfc29b3e68048faf101ae0b14326189c0a1fd3207130f62f35bc4e2070f4a9387
abbrev v229 := 0x4339575cd76f904f08d402a6ba165c7d5b96fb78dcdb20c62845d3d90388a25b90a577d58f9ceca9708b8982d634f755a3ae804c070f8777be
abbrev v230 := 0x5babaf57410234a06e824407a033e599dce02f80e2a1d4fcdb7b39a2f1fe54ff50f3b5dab91ca4fdecbbd2882cb2990af1f88b1a62f1c7710d
abbrev v231 := 0x24a13085e8b6a88217c382605dea290c24fa560d95e582ef0617b84d24063bfa9350032eaf256d95873952d20e745990a56ba9954474258831

lemma acP {α : Type} {P : α → Prop} {x : α} {l : List α}
    (h : P x) (t : ∀ a ∈ l, P a) : ∀ a ∈ x :: l, P a :=
  List.forall_mem_cons.2 ⟨h,t⟩

lemma aoP {α : Type} {P : α → Prop} {x : α} (h : P x) :
    ∀ a ∈ [x], P a := by
  intro a ha
  rw [List.mem_singleton.mp ha]
  exact h

open Nat renaming Prime → Pr

lemma pr_0 : Pr 2 := smP rfl
lemma pr_1 : Pr 3 := smP rfl
lemma pr_2 : Pr 5 := smP rfl
lemma pr_3 : Pr 7 := smP rfl
lemma pr_4 : Pr 11 := smP rfl
lemma pr_5 : Pr 13 := smP rfl
lemma pr_6 : Pr 17 := smP rfl
lemma pr_7 : Pr 19 := smP rfl
lemma pr_8 : Pr 23 := smP rfl
lemma pr_9 : Pr 29 := smP rfl
lemma pr_10 : Pr 31 := smP rfl
lemma pr_11 : Pr 37 := smP rfl
lemma pr_12 : Pr 41 := smP rfl
lemma pr_13 : Pr 43 := smP rfl
lemma pr_14 : Pr 47 := smP rfl
lemma pr_15 : Pr 53 := smP rfl
lemma pr_16 : Pr 59 := smP rfl
lemma pr_17 : Pr 61 := smP rfl
lemma pr_18 : Pr 67 := smP rfl
lemma pr_19 : Pr 73 := smP rfl
lemma pr_20 : Pr 79 := smP rfl
lemma pr_21 : Pr 89 := smP rfl
lemma pr_22 : Pr 97 := smP rfl
lemma pr_23 : Pr 103 := smP rfl
lemma pr_24 : Pr 107 := smP rfl
lemma pr_25 : Pr 109 := smP rfl
lemma pr_26 : Pr 127 := smP rfl
lemma pr_27 : Pr 131 := smP rfl
lemma pr_28 : Pr 139 := smP rfl
lemma pr_29 : Pr 151 := smP rfl
lemma pr_30 : Pr 163 := smP rfl
lemma pr_31 : Pr 181 := smP rfl
lemma pr_32 : Pr 223 := smP rfl
lemma pr_33 : Pr 241 := smP rfl
lemma pr_34 : Pr 257 := smP rfl
lemma pr_35 : Pr 293 := smP rfl
lemma pr_36 : Pr 311 := smP rfl
lemma pr_37 : Pr 313 := smP rfl
lemma pr_38 : Pr 331 := smP rfl
lemma pr_39 : Pr 353 := smP rfl
lemma pr_40 : Pr 397 := smP rfl
lemma pr_41 : Pr 409 := smP rfl
lemma pr_42 : Pr 463 := smP rfl
lemma pr_43 : Pr 577 := smP rfl
lemma pr_44 : Pr 683 := smP rfl
lemma pr_45 : Pr 709 := smP rfl
lemma pr_46 : Pr 881 := smP rfl
lemma pr_47 : Pr 919 := smP rfl
lemma pr_48 : Pr 953 := smP rfl
lemma pr_49 : Pr 1091 := smP rfl
lemma pr_50 : Pr 1123 := smP rfl
lemma pr_51 : Pr 1151 := smP rfl
lemma pr_52 : Pr 1249 := smP rfl
lemma pr_53 : Pr 1429 := smP rfl
lemma pr_54 : Pr 1453 := smP rfl
lemma pr_55 : Pr 1531 := smP rfl
lemma pr_56 : Pr 1607 := smP rfl
lemma pr_57 : Pr 1741 := smP rfl
lemma pr_58 : Pr 1747 := smP rfl
lemma pr_59 : Pr 1861 := smP rfl
lemma pr_60 : Pr 1979 := smP rfl
lemma pr_61 : Pr 2521 := smP rfl
lemma pr_62 : Pr 2539 := smP rfl
lemma pr_63 : Pr 2731 := smP rfl
lemma pr_64 : Pr 2749 := smP rfl
lemma pr_65 : Pr 2957 := smP rfl
lemma pr_66 : Pr 3119 := smP rfl
lemma pr_67 : Pr 3923 := smP rfl
lemma pr_68 : Pr 4289 := smP rfl
lemma pr_69 : Pr 4621 := smP rfl
lemma pr_70 : Pr 5393 := smP rfl
lemma pr_71 : Pr 5419 := smP rfl
lemma pr_72 : Pr 6163 := smP rfl
lemma pr_73 : Pr 7963 := smP rfl
lemma pr_74 : Pr 8191 := smP rfl
lemma pr_75 : Pr 9547 := smP rfl

lemma pr_76 : Pr 15401 :=
  @pc3 _ 56 2 50 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 3, 3, 7700), (7, 1, 2, 2703)] rfl rfl (acP pr_0 (aoP pr_3)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_77 : Pr 17807 :=
  @pc3 _ 29 2 0 (ltB rfl) (ltB rfl) (ltB rfl)
    [(29, 1, 2, 11829)] rfl rfl (aoP pr_9) rfl (Or.inl (ltB rfl))
lemma pr_78 : Pr 18251 :=
  @pc3 _ 73 2 30 (ltB rfl) (ltB rfl) (ltB rfl)
    [(73, 1, 2, 2194)] rfl rfl (aoP pr_19) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_79 : Pr 21737 :=
  @pc3 _ 88 2 70 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 3, 3, 10868), (11, 1, 2, 7760)] rfl rfl (acP pr_0 (aoP pr_4)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_80 : Pr 26849 :=
  @pc3 _ 32 2 0 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 5, 3, 13424)] rfl rfl (aoP pr_0) rfl (Or.inl (ltB rfl))
lemma pr_81 : Pr 27953 :=
  @pc2 _ 1747 2 (ltB rfl) (ltB rfl)
    [(1747, 1, 2, 21279)] rfl rfl (aoP pr_58) rfl
lemma pr_82 : Pr 30803 :=
  @pc2 _ 15401 2 (ltB rfl) (ltB rfl)
    [(15401, 1, 2, 10268)] rfl rfl (aoP pr_76) rfl
lemma pr_83 : Pr 31223 :=
  @pc3 _ 67 2 63 (ltB rfl) (ltB rfl) (ltB rfl)
    [(67, 1, 2, 30435)] rfl rfl (aoP pr_18) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_84 : Pr 34297 :=
  @pc2 _ 1429 2 (ltB rfl) (ltB rfl)
    [(1429, 1, 2, 22836)] rfl rfl (aoP pr_53) rfl
lemma pr_85 : Pr 43691 :=
  @pc3 _ 85 2 0 (ltB rfl) (ltB rfl) (ltB rfl)
    [(5, 1, 3, 11099), (17, 1, 2, 9709)] rfl rfl (acP pr_2 (aoP pr_6)) rfl (Or.inl (ltB rfl))
lemma pr_86 : Pr 47779 :=
  @pc2 _ 7963 2 (ltB rfl) (ltB rfl)
    [(7963, 1, 2, 3792)] rfl rfl (aoP pr_73) rfl
lemma pr_87 : Pr 53699 :=
  @pc2 _ 26849 2 (ltB rfl) (ltB rfl)
    [(26849, 1, 2, 17900)] rfl rfl (aoP pr_80) rfl
lemma pr_88 : Pr 58171 :=
  @pc3 _ 42 2 39 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 2, 29085), (3, 1, 2, 37853), (7, 1, 2, 49362)] rfl rfl (acP pr_0 (acP pr_1 (aoP pr_3))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_89 : Pr 61681 :=
  @pc3 _ 48 2 35 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 4, 17, 30840), (3, 1, 3, 27024)] rfl rfl (acP pr_0 (aoP pr_1)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_90 : Pr 62467 :=
  @pc3 _ 58 2 31 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 2, 31233), (29, 1, 2, 25868)] rfl rfl (acP pr_0 (aoP pr_9)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_91 : Pr 65537 :=
  @pc2 _ 65536 3 (ltB rfl) (ltB rfl)
    [(2, 16, 3, 32768)] rfl rfl (aoP pr_0) rfl
lemma pr_92 : Pr 65551 :=
  @pc3 _ 57 3 4 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 1, 3, 64396), (19, 1, 2, 29001)] rfl rfl (acP pr_1 (aoP pr_7)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_93 : Pr 75503 :=
  @pc2 _ 5393 3 (ltB rfl) (ltB rfl)
    [(5393, 1, 2, 67696)] rfl rfl (aoP pr_70) rfl
lemma pr_94 : Pr 109507 :=
  @pc2 _ 18251 3 (ltB rfl) (ltB rfl)
    [(18251, 1, 2, 50408)] rfl rfl (aoP pr_78) rfl
lemma pr_95 : Pr 130423 :=
  @pc2 _ 21737 3 (ltB rfl) (ltB rfl)
    [(21737, 1, 2, 60036)] rfl rfl (aoP pr_79) rfl
lemma pr_96 : Pr 131071 :=
  @pc3 _ 51 3 14 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 1, 3, 94682), (17, 1, 2, 513)] rfl rfl (acP pr_1 (aoP pr_6)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_97 : Pr 137791 :=
  @pc3 _ 90 3 0 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 3, 68895), (3, 2, 3, 135553), (5, 1, 2, 108850)] rfl rfl (acP pr_0 (acP pr_1 (aoP pr_2))) rfl (Or.inl (ltB rfl))
lemma pr_98 : Pr 151007 :=
  @pc2 _ 75503 3 (ltB rfl) (ltB rfl)
    [(75503, 1, 2, 50336)] rfl rfl (aoP pr_93) rfl
lemma pr_99 : Pr 166841 :=
  @pc3 _ 215 3 130 (ltB rfl) (ltB rfl) (ltB rfl)
    [(5, 1, 3, 46509), (43, 1, 2, 102037)] rfl rfl (acP pr_2 (aoP pr_13)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_100 : Pr 174763 :=
  @pc3 _ 63 3 0 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 2, 11, 27894), (7, 1, 3, 54890)] rfl rfl (acP pr_1 (aoP pr_3)) rfl (Or.inl (ltB rfl))
lemma pr_101 : Pr 205783 :=
  @pc2 _ 34297 3 (ltB rfl) (ltB rfl)
    [(34297, 1, 2, 16332)] rfl rfl (aoP pr_84) rfl
lemma pr_102 : Pr 218513 :=
  @pc3 _ 112 3 46 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 4, 3, 109256), (7, 1, 2, 76549)] rfl rfl (acP pr_0 (aoP pr_3)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_103 : Pr 240263 :=
  @pc3 _ 67 3 31 (ltB rfl) (ltB rfl) (ltB rfl)
    [(67, 1, 2, 8881)] rfl rfl (aoP pr_18) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_104 : Pr 257561 :=
  @pc3 _ 235 3 155 (ltB rfl) (ltB rfl) (ltB rfl)
    [(5, 1, 3, 53622), (47, 1, 2, 246189)] rfl rfl (acP pr_2 (aoP pr_14)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_105 : Pr 262657 :=
  @pc2 _ 513 3 (ltB rfl) (ltB rfl)
    [(3, 3, 2, 175275), (19, 1, 3, 226764)] rfl rfl (acP pr_1 (aoP pr_7)) rfl
lemma pr_106 : Pr 320923 :=
  @pc3 _ 81 3 72 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 4, 2, 214137)] rfl rfl (aoP pr_1) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_107 : Pr 369181 :=
  @pc3 _ 140 3 116 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 2, 2, 184590), (5, 1, 2, 261204), (7, 1, 2, 227188)] rfl rfl (acP pr_0 (acP pr_2 (aoP pr_3))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_108 : Pr 480527 :=
  @pc2 _ 240263 3 (ltB rfl) (ltB rfl)
    [(240263, 1, 2, 160176)] rfl rfl (aoP pr_103) rfl
lemma pr_109 : Pr 524287 :=
  @pc3 _ 133 3 84 (ltB rfl) (ltB rfl) (ltB rfl)
    [(7, 1, 3, 439504), (19, 1, 2, 515965)] rfl rfl (acP pr_3 (aoP pr_7)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_110 : Pr 599479 :=
  @pc3 _ 93 3 23 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 1, 2, 199143), (31, 1, 3, 41367)] rfl rfl (acP pr_1 (aoP pr_10)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_111 : Pr 600823 :=
  @pc3 _ 261 3 213 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 2, 2, 268418), (29, 1, 2, 550666)] rfl rfl (acP pr_1 (aoP pr_9)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_112 : Pr 906043 :=
  @pc2 _ 151007 3 (ltB rfl) (ltB rfl)
    [(151007, 1, 2, 158198)] rfl rfl (aoP pr_98) rfl
lemma pr_113 : Pr 966583 :=
  @pc2 _ 53699 3 (ltB rfl) (ltB rfl)
    [(53699, 1, 2, 652814)] rfl rfl (aoP pr_87) rfl
lemma pr_114 : Pr 1044587 :=
  @pc3 _ 409 3 99 (ltB rfl) (ltB rfl) (ltB rfl)
    [(409, 1, 2, 171489)] rfl rfl (aoP pr_41) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_115 : Pr 1051139 :=
  @pc2 _ 47779 3 (ltB rfl) (ltB rfl)
    [(47779, 1, 2, 554839)] rfl rfl (aoP pr_86) rfl
lemma pr_116 : Pr 1095071 :=
  @pc2 _ 109507 3 (ltB rfl) (ltB rfl)
    [(109507, 1, 2, 672243)] rfl rfl (aoP pr_94) rfl
lemma pr_117 : Pr 1304231 :=
  @pc2 _ 130423 3 (ltB rfl) (ltB rfl)
    [(130423, 1, 2, 1068373)] rfl rfl (aoP pr_95) rfl
lemma pr_118 : Pr 1377911 :=
  @pc2 _ 137791 3 (ltB rfl) (ltB rfl)
    [(137791, 1, 2, 255917)] rfl rfl (aoP pr_97) rfl
lemma pr_119 : Pr 1455767 :=
  @pc3 _ 118 3 61 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 5, 727883), (59, 1, 2, 347052)] rfl rfl (acP pr_0 (aoP pr_16)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_120 : Pr 1540151 :=
  @pc2 _ 30803 3 (ltB rfl) (ltB rfl)
    [(30803, 1, 2, 1005414)] rfl rfl (aoP pr_82) rfl
lemma pr_121 : Pr 1545367 :=
  @pc2 _ 257561 3 (ltB rfl) (ltB rfl)
    [(257561, 1, 2, 269826)] rfl rfl (aoP pr_104) rfl
lemma pr_122 : Pr 1679281 :=
  @pc3 _ 240 3 35 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 4, 11, 839640), (3, 1, 2, 268155), (5, 1, 2, 1166287)] rfl rfl (acP pr_0 (acP pr_1 (aoP pr_2))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_123 : Pr 1935827 :=
  @pc2 _ 31223 3 (ltB rfl) (ltB rfl)
    [(31223, 1, 2, 296815)] rfl rfl (aoP pr_83) rfl
lemma pr_124 : Pr 2190143 :=
  @pc2 _ 1095071 3 (ltB rfl) (ltB rfl)
    [(1095071, 1, 2, 730048)] rfl rfl (aoP pr_116) rfl
lemma pr_125 : Pr 2796203 :=
  @pc3 _ 178 3 40 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 2, 1398101), (89, 1, 3, 2790320)] rfl rfl (acP pr_0 (aoP pr_21)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_126 : Pr 3866333 :=
  @pc2 _ 966583 3 (ltB rfl) (ltB rfl)
    [(966583, 1, 2, 3350822)] rfl rfl (aoP pr_113) rfl
lemma pr_127 : Pr 7275479 :=
  @pc3 _ 262 3 258 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 7, 3637739), (131, 1, 2, 3341534)] rfl rfl (acP pr_0 (aoP pr_27)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_128 : Pr 8352709 :=
  @pc3 _ 273 3 0 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 1, 3, 2781687), (7, 1, 2, 2810889), (13, 1, 2, 1350763)] rfl rfl (acP pr_1 (acP pr_3 (aoP pr_5))) rfl (Or.inl (ltB rfl))
lemma pr_129 : Pr 9234079 :=
  @pc3 _ 258 3 185 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 3, 4617039), (3, 1, 3, 213673), (43, 1, 2, 1249181)] rfl rfl (acP pr_0 (acP pr_1 (aoP pr_13))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_130 : Pr 9391691 :=
  @pc3 _ 385 3 138 (ltB rfl) (ltB rfl) (ltB rfl)
    [(5, 1, 2, 4706293), (7, 1, 2, 8461928), (11, 1, 2, 7255955)] rfl rfl (acP pr_2 (acP pr_3 (aoP pr_4))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_131 : Pr 10075687 :=
  @pc2 _ 1679281 3 (ltB rfl) (ltB rfl)
    [(1679281, 1, 2, 7996577)] rfl rfl (aoP pr_122) rfl
lemma pr_132 : Pr 11023289 :=
  @pc2 _ 1377911 3 (ltB rfl) (ltB rfl)
    [(1377911, 1, 2, 7175945)] rfl rfl (aoP pr_118) rfl
lemma pr_133 : Pr 13896143 :=
  @pc3 _ 1339 3 1004 (ltB rfl) (ltB rfl) (ltB rfl)
    [(13, 1, 2, 456040), (103, 1, 2, 7575144)] rfl rfl (acP pr_5 (aoP pr_23)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_134 : Pr 15790321 :=
  @pc3 _ 315 3 34 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 2, 3, 5662557), (5, 1, 3, 13979445), (7, 1, 2, 11146108)] rfl rfl (acP pr_1 (acP pr_2 (aoP pr_3))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_135 : Pr 18837001 :=
  @pc3 _ 504 4 77 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 3, 11, 9418500), (3, 2, 2, 10922), (7, 1, 3, 2691412)] rfl rfl (acP pr_0 (acP pr_1 (aoP pr_3))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_136 : Pr 22366891 :=
  @pc3 _ 315 4 127 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 2, 3, 22364160), (5, 1, 3, 9505216), (7, 1, 3, 4886278)] rfl rfl (acP pr_1 (acP pr_2 (aoP pr_3))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_137 : Pr 29583121 :=
  @pc3 _ 336 4 0 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 4, 11, 14791560), (3, 1, 2, 16521525), (7, 1, 2, 18202744)] rfl rfl (acP pr_0 (acP pr_1 (aoP pr_3))) rfl (Or.inl (ltB rfl))
lemma pr_138 : Pr 30217981 :=
  @pc3 _ 780 4 520 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 2, 2, 15108990), (3, 1, 5, 28818949), (5, 1, 2, 551845), (13, 1, 2, 18411426)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_2 (aoP pr_5)))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_139 : Pr 40302749 :=
  @pc2 _ 10075687 4 (ltB rfl) (ltB rfl)
    [(10075687, 1, 2, 2686850)] rfl rfl (aoP pr_131) rfl
lemma pr_140 : Pr 41432641 :=
  @pc3 _ 960 4 918 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 6, 7, 20716320), (3, 1, 2, 5233020), (5, 1, 2, 5368370)] rfl rfl (acP pr_0 (acP pr_1 (aoP pr_2))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_141 : Pr 43802861 :=
  @pc2 _ 2190143 4 (ltB rfl) (ltB rfl)
    [(2190143, 1, 2, 37109001)] rfl rfl (aoP pr_124) rfl
lemma pr_142 : Pr 61814681 :=
  @pc2 _ 1545367 4 (ltB rfl) (ltB rfl)
    [(1545367, 1, 2, 13703871)] rfl rfl (aoP pr_121) rfl
lemma pr_143 : Pr 72788351 :=
  @pc2 _ 1455767 4 (ltB rfl) (ltB rfl)
    [(1455767, 1, 2, 13199724)] rfl rfl (aoP pr_119) rfl
lemma pr_144 : Pr 145576703 :=
  @pc2 _ 72788351 4 (ltB rfl) (ltB rfl)
    [(72788351, 1, 2, 48525568)] rfl rfl (aoP pr_143) rfl
lemma pr_145 : Pr 196917841 :=
  @pc3 _ 720 4 615 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 4, 11, 98458920), (3, 2, 2, 126262669), (5, 1, 2, 99330907)] rfl rfl (acP pr_0 (acP pr_1 (aoP pr_2))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_146 : Pr 208125523 :=
  @pc2 _ 1051139 4 (ltB rfl) (ltB rfl)
    [(1051139, 1, 2, 77900013)] rfl rfl (aoP pr_115) rfl
lemma pr_147 : Pr 234776411 :=
  @pc3 _ 1265 4 903 (ltB rfl) (ltB rfl) (ltB rfl)
    [(5, 1, 2, 211048127), (11, 1, 2, 167391246), (23, 1, 3, 207609299)] rfl rfl (acP pr_2 (acP pr_4 (aoP pr_8))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_148 : Pr 255797413 :=
  @pc3 _ 1572 4 804 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 2, 2, 127898706), (3, 1, 2, 222390808), (131, 1, 2, 80259634)] rfl rfl (acP pr_0 (acP pr_1 (aoP pr_27))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_149 : Pr 262817167 :=
  @pc2 _ 43802861 4 (ltB rfl) (ltB rfl)
    [(43802861, 1, 2, 196069950)] rfl rfl (aoP pr_141) rfl
lemma pr_150 : Pr 313968931 :=
  @pc3 _ 930 4 0 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 2, 156984465), (3, 1, 2, 294534465), (5, 1, 2, 252619919), (31, 1, 2, 7684257)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_2 (aoP pr_10)))) rfl (Or.inl (ltB rfl))
lemma pr_151 : Pr 377604937 :=
  @pc3 _ 4104 4 1720 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 3, 5, 188802468), (3, 3, 2, 49904806), (19, 1, 2, 147657148)] rfl rfl (acP pr_0 (acP pr_1 (aoP pr_7))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_152 : Pr 480172109 :=
  @pc2 _ 9234079 4 (ltB rfl) (ltB rfl)
    [(9234079, 1, 2, 411694686)] rfl rfl (aoP pr_129) rfl
lemma pr_153 : Pr 626752201 :=
  @pc2 _ 1044587 4 (ltB rfl) (ltB rfl)
    [(1044587, 1, 2, 559898322)] rfl rfl (aoP pr_114) rfl
lemma pr_154 : Pr 715827883 :=
  @pc3 _ 1302 4 344 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 2, 357913941), (3, 1, 5, 665198305), (7, 1, 3, 552255240), (31, 1, 2, 381774871)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_3 (aoP pr_10)))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_155 : Pr 1002593101 :=
  @pc3 _ 1668 4 593 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 2, 2, 501296550), (3, 1, 5, 467627826), (139, 1, 2, 106032677)] rfl rfl (acP pr_0 (acP pr_1 (aoP pr_28))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_156 : Pr v0 :=
  @pc3 _ 1386 4 1247 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 3, 1073741823), (3, 2, 5, 1642991068), (7, 1, 3, 678693448), (11, 1, 3, 1763801231)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_3 (aoP pr_4)))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_157 : Pr 2414250301 :=
  @pc3 _ 2100 4 941 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 2, 2, 1207125150), (3, 1, 2, 2286153667), (5, 2, 5, 565197328), (7, 1, 2, 133664780)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_2 (aoP pr_3)))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_158 : Pr 2817316933 :=
  @pc2 _ 234776411 4 (ltB rfl) (ltB rfl)
    [(234776411, 1, 2, 263499972)] rfl rfl (aoP pr_147) rfl
lemma pr_159 : Pr 3250255669 :=
  @pc3 _ 4289 4 2947 (ltB rfl) (ltB rfl) (ltB rfl)
    [(4289, 1, 2, 682891200)] rfl rfl (aoP pr_68) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_160 : Pr 4205074673 :=
  @pc2 _ 262817167 4 (ltB rfl) (ltB rfl)
    [(262817167, 1, 2, 2392596695)] rfl rfl (aoP pr_149) rfl
lemma pr_161 : Pr 4278255361 :=
  @pc3 _ 3840 4 527 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 8, 11, 2139127680), (3, 1, 3, 4189671065), (5, 1, 2, 2563623834)] rfl rfl (acP pr_0 (acP pr_1 (aoP pr_2))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_162 : Pr 11159356577 :=
  @pc3 _ 2749 5 1898 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2749, 1, 2, 136211787)] rfl rfl (aoP pr_64) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_163 : Pr 11269267733 :=
  @pc2 _ 2817316933 5 (ltB rfl) (ltB rfl)
    [(2817316933, 1, 2, 9766698702)] rfl rfl (aoP pr_158) rfl
lemma pr_164 : Pr 11794919231 :=
  @pc2 _ 11023289 5 (ltB rfl) (ltB rfl)
    [(11023289, 1, 2, 8953085557)] rfl rfl (aoP pr_132) rfl
lemma pr_165 : Pr 35927061463 :=
  @pc3 _ 41337 5 1048 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 3, 2, 30615685534), (1531, 1, 2, 33346134247)] rfl rfl (acP pr_1 (aoP pr_55)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_166 : Pr 50460896077 :=
  @pc2 _ 4205074673 5 (ltB rfl) (ltB rfl)
    [(4205074673, 1, 2, 38101365243)] rfl rfl (aoP pr_160) rfl
lemma pr_167 : Pr 66745282421 :=
  @pc3 _ 4405 5 3366 (ltB rfl) (ltB rfl) (ltB rfl)
    [(5, 1, 2, 14619292536), (881, 1, 2, 11587309937)] rfl rfl (acP pr_2 (aoP pr_46)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_168 : Pr 77787881659 :=
  @pc2 _ 480172109 5 (ltB rfl) (ltB rfl)
    [(480172109, 1, 2, 42367963610)] rfl rfl (aoP pr_152) rfl
lemma pr_169 : Pr 83441974621 :=
  @pc3 _ 11769 5 5041 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 1, 2, 17187527557), (3923, 1, 2, 46775805039)] rfl rfl (acP pr_1 (aoP pr_67)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_170 : Pr 134473349011 :=
  @pc3 _ 7098 5 675 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 2, 67236674505), (3, 1, 3, 127124809406), (7, 1, 2, 62735532095), (13, 2, 2, 22445927429)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_3 (aoP pr_5)))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_171 : Pr 171286683251 :=
  @pc2 _ 40302749 5 (ltB rfl) (ltB rfl)
    [(40302749, 1, 2, 116965248226)] rfl rfl (aoP pr_139) rfl
lemma pr_172 : Pr 179265994321 :=
  @pc3 _ 11760 5 2746 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 4, 11, 89632997160), (3, 1, 2, 62675408702), (5, 1, 2, 136947707042), (7, 2, 2, 116502891926)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_2 (aoP pr_3)))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_173 : Pr 204521695561 :=
  @pc3 _ 6552 5 1420 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 3, 11, 102260847780), (3, 2, 2, 9626483876), (7, 1, 5, 105194572584), (13, 1, 2, 93286822555)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_3 (aoP pr_5)))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_174 : Pr 392943879511 :=
  @pc3 _ 7665 5 1162 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 1, 5, 49628070159), (5, 1, 2, 10672236348), (7, 1, 2, 161255905268), (73, 1, 2, 143608071757)] rfl rfl (acP pr_1 (acP pr_2 (acP pr_3 (aoP pr_19)))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_175 : Pr 504608960771 :=
  @pc2 _ 50460896077 5 (ltB rfl) (ltB rfl)
    [(50460896077, 1, 2, 459228682774)] rfl rfl (aoP pr_166) rfl
lemma pr_176 : Pr 541203384023 :=
  @pc3 _ 14398 5 10008 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 5, 270601692011), (23, 1, 2, 18669729669), (313, 1, 2, 504535257575)] rfl rfl (acP pr_0 (acP pr_8 (aoP pr_37))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_177 : Pr 614671002901 :=
  @pc3 _ 14425 5 0 (ltB rfl) (ltB rfl) (ltB rfl)
    [(5, 2, 3, 225765439948), (577, 1, 2, 349128805276)] rfl rfl (acP pr_2 (aoP pr_43)) rfl (Or.inl (ltB rfl))
lemma pr_178 : Pr 696438947153 :=
  @pc2 _ 145576703 5 (ltB rfl) (ltB rfl)
    [(145576703, 1, 2, 308600679634)] rfl rfl (aoP pr_144) rfl
lemma pr_179 : Pr 1440528320401 :=
  @pc3 _ 15600 6 5156 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 4, 17, 720264160200), (3, 1, 2, 526065075050), (5, 2, 2, 1226190251609), (13, 1, 2, 1410552299974)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_2 (aoP pr_5)))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_180 : Pr 1914069896149 :=
  @pc3 _ 28797 6 4206 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 1, 2, 1523819779248), (29, 1, 2, 117149930051), (331, 1, 2, 28152945410)] rfl rfl (acP pr_1 (acP pr_9 (aoP pr_38))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_181 : Pr 2932031007403 :=
  @pc3 _ 16383 6 0 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 1, 3, 1415826714131), (43, 1, 2, 2045619679645), (127, 1, 3, 821682259146)] rfl rfl (acP pr_1 (acP pr_13 (aoP pr_26))) rfl (Or.inl (ltB rfl))
lemma pr_182 : Pr 4363953127297 :=
  @pc3 _ 18669 6 18102 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 1, 5, 1664058510465), (7, 2, 2, 3112276648924), (127, 1, 3, 4256467697879)] rfl rfl (acP pr_1 (acP pr_3 (aoP pr_26))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_183 : Pr v1 :=
  @pc3 _ 18963 6 16044 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 2, 3, 1318630429302), (7, 2, 2, 1256508922715), (43, 1, 3, 3052431025080)] rfl rfl (acP pr_1 (acP pr_3 (aoP pr_13))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_184 : Pr 0x924925b6db7 :=
  @pc3 _ 22517 6 3844 (ltB rfl) (ltB rfl) (ltB rfl)
    [(11, 1, 3, 2418291950755), (23, 1, 2, 9095279346109), (89, 1, 3, 747360112689)] rfl rfl (acP pr_4 (acP pr_8 (aoP pr_21))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_185 : Pr 0xba1954f38bb :=
  @pc2 _ 11159356577 6 (ltB rfl) (ltB rfl)
    [(11159356577, 1, 2, 8151545640516)] rfl rfl (aoP pr_162) rfl
lemma pr_186 : Pr 0xbd3a38ac56d :=
  @pc3 _ 600823 6 13367 (ltB rfl) (ltB rfl) (ltB rfl)
    [(600823, 1, 2, 9003640518817)] rfl rfl (aoP pr_111) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_187 : Pr 0xc4df290267d :=
  @pc3 _ 35359 6 31687 (ltB rfl) (ltB rfl) (ltB rfl)
    [(19, 1, 2, 0x92f9f058a3d), (1861, 1, 2, 0xabcb37ea5b7)] rfl rfl (acP pr_7 (aoP pr_59)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_188 : Pr 0xfcce6105b99 :=
  @pc3 _ 32347 6 15980 (ltB rfl) (ltB rfl) (ltB rfl)
    [(7, 1, 2, 0xc05118ec4ce), (4621, 1, 2, 8168371392087)] rfl rfl (acP pr_3 (aoP pr_69)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_189 : Pr 68629840493971 :=
  @pc2 _ 11269267733 6 (ltB rfl) (ltB rfl)
    [(11269267733, 1, 2, 25637713281706)] rfl rfl (aoP pr_163) rfl
lemma pr_190 : Pr 0x60d5d85bb3b5 :=
  @pc3 _ 60060 6 22520 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 2, 2, 53235787094490), (3, 1, 2, 18971060058171), (5, 1, 3, 52105598058094), (7, 1, 2, 32998401098555), (11, 1, 2, 31372342370854), (13, 1, 2, 57053264177554)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_3 (acP pr_4 (aoP pr_5)))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_191 : Pr 0x8425296b5bdf :=
  @pc3 _ 57330 6 34984 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 3, 72647571779055), (3, 2, 5, 46909184148494), (5, 1, 2, 0x69d0ef89297f), (7, 2, 3, 0x7c7b02637a2e), (13, 1, 2, 79784368984937)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_3 (aoP pr_5))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_192 : Pr 0xe70a8f998d77 :=
  @pc2 _ 66745282421 6 (ltB rfl) (ltB rfl)
    [(66745282421, 1, 2, 0xce977c1f71f1)] rfl rfl (aoP pr_167) rfl
lemma pr_193 : Pr 0x48ec17528a16d :=
  @pc3 _ 196653 7 104343 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 1, 2, 595384883605611), (65551, 1, 2, 0x62cc6d2ba386)] rfl rfl (acP pr_1 (aoP pr_92)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_194 : Pr 0x2bb1d40efc3f21 :=
  @pc3 _ 305504 7 106664 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 5, 3, 6149474170576784), (9547, 1, 2, 5485126361579149)] rfl rfl (acP pr_0 (aoP pr_75)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_195 : Pr 0x2d7dd0dea893e5 :=
  @pc3 _ 249868 7 219821 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 2, 2, 6402354997119474), (62467, 1, 2, 0x7489202060eba)] rfl rfl (acP pr_0 (aoP pr_90)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_196 : Pr 0x30a071d5a25eb5 :=
  @pc3 _ 480527 7 28883 (ltB rfl) (ltB rfl) (ltB rfl)
    [(480527, 1, 2, 9187117035387268)] rfl rfl (aoP pr_108) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_197 : Pr v2 :=
  @pc3 _ 885780 8 16587 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 2, 2, 0xb8959108ed89be), (3, 2, 2, 0xdebe17f0199318), (5, 1, 2, 84035159099052358), (7, 1, 2, 0xb7e2dde4bdc9b9), (19, 1, 2, 0x6be929776f4c97), (37, 1, 2, 0xc55af8211c9516)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_3 (acP pr_7 (aoP pr_11)))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_198 : Pr v3 :=
  @pc2 _ 0xc4df290267d 8 (ltB rfl) (ltB rfl)
    [(0xc4df290267d, 1, 3, 0x3e1c336e8724f07)] rfl rfl (aoP pr_187) rfl
lemma pr_199 : Pr v4 :=
  @pc3 _ 926838 8 0 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 3, 0x49249249b6db6db), (3, 2, 5, 0x61861864f3cf3cf), (11, 1, 3, 0x60ba45fb7429d63), (31, 1, 2, 0x4343c7ace62982a), (151, 1, 3, 0x84d75f73d51aba6)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_4 (acP pr_10 (aoP pr_29))))) rfl (Or.inl (ltB rfl))
lemma pr_200 : Pr 0xa68ddf17b496fbd :=
  @pc2 _ 1914069896149 8 (ltB rfl) (ltB rfl)
    [(1914069896149, 1, 2, 0x8d4a22a9dcb1fd5)] rfl rfl (aoP pr_180) rfl
lemma pr_201 : Pr v5 :=
  @pc3 _ 1133670 8 289032 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 2, 0x565aab74adeb509), (3, 1, 3, 0xaab88a3962c6804), (5, 1, 2, 0x4729dd497e4d91d), (23, 1, 2, 0x9c2db47867500a0), (31, 1, 2, 0x79851da02705ded), (53, 1, 2, 0x25a36224eb37e8f)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_8 (acP pr_10 (aoP pr_15)))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_202 : Pr v6 :=
  @pc3 _ 1551550 8 777556 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 3, 0xfffffffffffffff), (5, 2, 3, 0x14a36154d2453792), (7, 1, 3, 0x1936edab0ecf4b0d), (11, 1, 3, 0x29d8c1b1b17e3d8), (13, 1, 3, 0x627ae8841121318), (31, 1, 3, 0x960d1a9d29693d)] rfl rfl (acP pr_0 (acP pr_2 (acP pr_3 (acP pr_4 (acP pr_5 (aoP pr_10)))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_203 : Pr v7 :=
  @pc3 _ 2018580 8 260857 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 2, 2, 0x37c542e748794cca), (3, 1, 2, 0x3871c61019d01c75), (5, 1, 2, 0x58466b85fb710d50), (17, 1, 2, 0x140889f220893b95), (1979, 1, 2, 0xc295bcded23a872)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_6 (aoP pr_60))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_204 : Pr v8 :=
  @pc3 _ 2851206 8 876116 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 3, 0x4210a5295ad6bdef), (3, 1, 5, 0x27c75f22561de4bd), (17, 1, 2, 0x110c8cafd560b524), (27953, 1, 3, 0x6230799f54ac4e64)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_6 (aoP pr_81)))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_205 : Pr v9 :=
  @pc3 _ 4874880 8 3327832 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 7, 11, 0x7ebadf07710f1f40), (3, 1, 2, 0xae096965504e0790), (5, 1, 5, 0x9e13b83e312f8d78), (2539, 1, 2, 0x606fbd4c3a20d951)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_2 (aoP pr_62)))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_206 : Pr v10 :=
  @pc3 _ 10304860 9 8357968 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 2, 2, 0x8fd478bf4d164376), (5, 1, 2, 0xa45fe41733b37f16), (29, 1, 2, 0x617bc7310837038f), (109, 1, 2, 0xee87278bd39ed64f), (163, 1, 2, 0xf3790db6a09c9822)] rfl rfl (acP pr_0 (acP pr_2 (acP pr_9 (acP pr_25 (aoP pr_30))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_207 : Pr v11 :=
  @pc3 _ 3871654 9 2265164 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 2, 0x114c59f4d11578a81), (1935827, 1, 2, 0x151c399223c798907)] rfl rfl (acP pr_0 (aoP pr_123)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_208 : Pr v12 :=
  @pc3 _ 40028820 9 35869740 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 2, 2, 0x4925048d58427aaa9a), (3, 1, 2, 0x163da0c86fc1b46d8), (5, 1, 2, 0x69002ce444fbd10a4c), (13, 1, 2, 0xf97ce3e2caaa80b54), (19, 1, 2, 0x626ec3a2d55d7cd3d0), (37, 1, 2, 0x4df12704a8478970aa), (73, 1, 2, 0x1735a25a54213dec46)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_5 (acP pr_7 (acP pr_11 (aoP pr_19))))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_209 : Pr v13 :=
  @pc3 _ 66751984 10 55712120 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 4, 3, 0x61002b3d2f3f3ddc9b8), (13, 1, 2, 0xae32c7cf66894002ceb), (320923, 1, 2, 0x2d3a91f5c4b9511ee34)] rfl rfl (acP pr_0 (acP pr_5 (aoP pr_106))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_210 : Pr v14 :=
  @pc3 _ 57395520 10 46538506 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 6, 11, 0x6e401fcefcffd5e1ae0), (3, 3, 2, 0x310b89958ac4ed395f1), (5, 1, 2, 0xa285e5748bacfcda82c), (7, 1, 5, 0x91328efc6769d8cd96b), (13, 1, 2, 0x5dbdd6dede5ad1974b6), (73, 1, 2, 0x9a29b04417fbaf2272b)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_3 (acP pr_5 (aoP pr_19)))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_211 : Pr v15 :=
  @pc3 _ 516099056 11 297417194 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 4, 7, 0x155bbd3d9ef8936db5928), (11, 1, 2, 0x1842d2d5b7fb14e947015), (17, 1, 2, 0x352f5d117c85b0714560), (181, 1, 2, 0x10567b008e63f395aaceb), (953, 1, 2, 0x1eabb4c6bfa7e006d1cf6)] rfl rfl (acP pr_0 (acP pr_4 (acP pr_6 (acP pr_31 (aoP pr_48))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_212 : Pr v16 :=
  @pc3 _ 288121674 11 60104579 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 2, 0x80447ed238f0580538319), (3, 1, 5, 0x16c95d9311c096e3b5594), (53, 1, 2, 0xfd486d31e0ec142614852), (906043, 1, 2, 0xd207080f163a132cba4b0)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_15 (aoP pr_112)))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_213 : Pr v17 :=
  @pc3 _ 992079843 11 109531063 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 1, 2, 0x161f0d33cd91422e9a7b17), (1607, 1, 2, 0x1d86ba764b1d4ebf40e87c), (205783, 1, 2, 0x17331d66dae769fa438267)] rfl rfl (acP pr_1 (acP pr_56 (aoP pr_101))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_214 : Pr v18 :=
  @pc2 _ v11 11 (ltB rfl) (ltB rfl)
    [(v11, 1, 2, 0x5bed256a055e3919a37eed)] rfl rfl (aoP pr_207) rfl
lemma pr_215 : Pr v19 :=
  @pc3 _ 1643853930 12 887181316 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 3, 0xffffffffffffffffffffff), (3, 1, 3, 0x1a32fc218e31125fcdcd14a), (5, 1, 3, 0xa267b26049224e97bcfcd3), (17, 1, 3, 0x1d82a9444f6253b8d5f4c7e), (23, 1, 3, 0x1cd8ddaedc2034889f06354), (353, 1, 3, 0x308601e0ca9a5e0ad9b749), (397, 1, 3, 0x823aee0903a949357f893)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_6 (acP pr_8 (acP pr_39 (aoP pr_40))))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_216 : Pr v20 :=
  @pc3 _ 1153521603 12 840574466 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 2, 3, 0x4a2b80228f6b1611eec6cf1), (13, 1, 2, 0x3d7d36402c9e47861a54ea4), (29, 1, 2, 0x8792648adb9ad76e378fef), (109, 1, 2, 0x258d41b22903e9c2cf91fca), (3119, 1, 2, 0x3d7bc1bc3d5aca265b92b72)] rfl rfl (acP pr_1 (acP pr_5 (acP pr_9 (acP pr_25 (aoP pr_66))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_217 : Pr v21 :=
  @pc3 _ 2072529900 12 1966954158 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 2, 2, 0x48b6aca141fb6a2b1f8d5e2), (3, 2, 11, 0x3d9c121d085ada21f8ee886), (5, 2, 2, 0x6316bc3dea2416db3417163), (7, 1, 3, 0x90e68ecc1d378243398d7bc), (61, 1, 2, 0x252216b34e0dffda69fd62d), (5393, 1, 2, 0x672c5f6a7146fb6f6e31c38)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_3 (acP pr_17 (aoP pr_70)))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_218 : Pr v22 :=
  @pc3 _ 2812102482 12 23198084 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 2, 0x16d430d273d246aa6dd0539d), (3, 1, 5, 0xf512e2448344364a13c4111), (7, 1, 5, 0x1fbd9fa67a979216bdd798c8), (1151, 1, 2, 0x1491da035a768f2836973671), (58171, 1, 2, 0x13344591b809f7fbd40712f4)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_3 (acP pr_51 (aoP pr_88))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_219 : Pr v23 :=
  @pc3 _ 13014175140 13 5044483216 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 2, 2, 0x72c95bd86321e38cb6ce6682e), (3, 2, 2, 0xc0d2ed54016168726166dfa3d), (5, 1, 2, 0x9dbcc20b2ba4f64215a2f14ef), (29, 1, 2, 0x2f6d18b14564b5a073d3d77d), (67, 1, 2, 0xf1a5caea83c167ac383ecb3f), (127, 1, 2, 0x753e7728faffc7e634df75fe9), (293, 1, 2, 0x5fc04ca75dd4a1f1a094c96d1)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_9 (acP pr_18 (acP pr_26 (aoP pr_35))))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_220 : Pr v24 :=
  @pc2 _ v20 13 (ltB rfl) (ltB rfl)
    [(v20, 1, 2, 0x17d81367c7de9e5751899aed2c)] rfl rfl (aoP pr_216) rfl
lemma pr_221 : Pr v25 :=
  @pc3 _ 163115731548 14 73650450352 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 2, 2, 0x2c47a9ad66e24d169379cf6de36), (3, 2, 2, 0x280152e05580db2e54078837504), (7, 1, 2, 0x4729c354f2ef819ddc19d8f3cbd), (11, 1, 2, 0x3eb16c6ab0bf1dd4ea340e576d), (73, 1, 2, 0x28a07ead4947d53377882e54ced), (463, 1, 2, 0x34e66870fa3c244add855e736c4), (1741, 1, 2, 0x3796dd13ef70d6d83d5546c238)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_3 (acP pr_4 (acP pr_19 (acP pr_42 (aoP pr_57))))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_222 : Pr v26 :=
  @pc3 _ 186927321672 14 106391511058 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 3, 5, 0x800de072dc7befaad1080fa894c), (3, 4, 2, 0xc616519f9c1b842bab4fa8251ae), (7, 1, 2, 0x360977e796b62591f449299dbc0), (13, 1, 2, 0xfa237efce12d7aeeb588b9f54c9), (19, 1, 2, 0x3d70a3e619f509fd2b35612879e), (166841, 1, 2, 0xc8013f2f5cf934f78bec81fe602)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_3 (acP pr_5 (acP pr_7 (aoP pr_99)))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_223 : Pr v27 :=
  @pc2 _ v17 15 (ltB rfl) (ltB rfl)
    [(v17, 1, 2, 0x694ac5aa4e7aa5efd620054c5df51)] rfl rfl (aoP pr_213) rfl
lemma pr_224 : Pr v28 :=
  @pc3 _ 333618915754403 15 26372054043505 (ltB rfl) (ltB rfl) (ltB rfl)
    [(1304231, 1, 2, 0x55e109135badb8a5de713d2a536cb), (255797413, 1, 2, 0xd2b59116fff13b925d5932e9ab37)] rfl rfl (acP pr_117 (aoP pr_148)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_225 : Pr v29 :=
  @pc3 _ 46540253655131 15 24865718246449 (ltB rfl) (ltB rfl) (ltB rfl)
    [(1540151, 1, 2, 0x1ed18c5efd41692078aac1d7749d5), (30217981, 1, 2, 0x1e307435510414b24640b5e739444c)] rfl rfl (acP pr_120 (aoP pr_138)) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_226 : Pr v30 :=
  @pc2 _ v28 16 (ltB rfl) (ltB rfl)
    [(v28, 1, 2, 0x14676f8a96d90f17f89de6754f8a50c)] rfl rfl (aoP pr_224) rfl
lemma pr_227 : Pr v31 :=
  @pc3 _ 0xbd3a38ac56d 16 0x99fa7dd21ae (ltB rfl) (ltB rfl) (ltB rfl)
    [(0xbd3a38ac56d, 1, 2, 0x151fe3eb05e6f3776fe01164bac08f2)] rfl rfl (aoP pr_186) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_228 : Pr v32 :=
  @pc2 _ v29 17 (ltB rfl) (ltB rfl)
    [(v29, 1, 2, 0xae921735ecde323b99ad32ec0a66ffb49)] rfl rfl (aoP pr_225) rfl
lemma pr_229 : Pr v33 :=
  @pc3 _ 0x2bb1d40efc3f21 18 9782206412114392 (ltB rfl) (ltB rfl) (ltB rfl)
    [(0x2bb1d40efc3f21, 1, 2, 0x1d2ca4cc13f57b390022e8a627640a4eca1)] rfl rfl (aoP pr_194) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_230 : Pr v34 :=
  @pc2 _ v30 18 (ltB rfl) (ltB rfl)
    [(v30, 1, 2, 0x1e7cfe7181758482425ed030a8c01cc17d72)] rfl rfl (aoP pr_226) rfl
lemma pr_231 : Pr v35 :=
  @pc3 _ 561731373148572 19 433299645381796 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 2, 2, 0x32fce1cab2de9c732b41e3cca7340da04c6f2), (3, 2, 2, 0x144c4c8e9794559e9ca324d3253a9c3c60666), (11, 1, 2, 0x5f357d66482d4f54ee2e34b2f9c730754f5ae), (17, 1, 2, 0x65e9c9e85996cf36dab1a3b83eb96edd89d8a), (83441974621, 1, 2, 0x15bff419d15f4cce375a3668c6a378116b0d4)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_4 (acP pr_6 (aoP pr_169))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_232 : Pr v36 :=
  @pc3 _ 0xb798ac0bca350 20 0x88edf20de57ed (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 4, 5, 0x1576c86b84b00a7e5267550a4ddd1dc4dad6d58), (11, 1, 2, 0xbe399785e3d71874e340df6667e6d6842a4464), (61, 1, 2, 0x50b7c5b85e899fb51d7ab3e77005fe595ad6a2), (103, 1, 2, 0xcf456392d2bedfa1f3a4217d676849283f2fed), (311, 1, 2, 0x89c7a0b319d3afe5538e4aab975972e2768b65), (9391691, 1, 2, 0x171d5ab479a470074343e59f66c07f4706e19c2)] rfl rfl (acP pr_0 (acP pr_4 (acP pr_17 (acP pr_23 (acP pr_36 (aoP pr_130)))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_233 : Pr v37 :=
  prime_of_morr_cube (F := 0x8438afed44f9d6) (d := 3) (invD := 0x21a352938f01477db666634badc402a344f977826) (t1 := 0x5969be164ddb23) (t2 := 0x2acef1d6f71eb4)
    rfl (ltB rfl) (ltB rfl) (ltB rfl)
    rfl [⟨2, 1, 2, 1, [(6, 1351, 780), (20127, 0x2cb274ebb5c03b6e9592c440806d732201a5598b7, 0x3a6f0755046f7f9fcd5e2d3df86eb663861fbbb7c), (31658, v38, v39), (53309, 0x5121a74b0c4fb30771919d272522c91e49cf7d5a0, 0x2723db56f85a94dc649cc00a9e3eef1e85022141), (26514, v40, v41), (13106, v42, v43), (40496, v44, v45), (38080, v46, v47), (32412, v48, v49), (61126, v50, v51), (26738, 1, 0)], v52, 0, [(3, 26, 15), (10063, 0x5d3d90ae1d313024effbf4ebaf6705717ab2ab31, 0x6363c41f8822fde413263a0f5e6505d2b89ad853d), (48597, 0x4c202f1bbe377a27458d2bae7d5f7d80dabb9211, 0x5a7ae8b7bb2c807f2588d4fedbedc5cee03df6121), (26654, 0x44ee2167e5139bf00f27fd9141d0d46f9a159b008, 0x4bcd5dc988054506a5e1f2a70109192e8560c3bbb), (46025, 0x463260ce135a5cb230e445ce29bf047e59703b311, 0x37a297fd7d94c954b0f94c948563f884a1d3062b5), (6553, 0x458fa22b98302ab03f0a1a0eed99aa02413233fb7, 0x1f71acb7ecdaea9e13bfa02750c0572e9b4e00834), (20248, 0x1863d05305781d2ee7af358f4273c09f7d38563c9, 0x1c1c268c38a4483181948b9c9f98cf0681f66912d), (19040, 0xd33ed9d1b72efc1a37833298a0b677d284f79310, 0x113545bfb083f8bfaca2a2c6ab342a0450fdc87d1), (16206, 0x2ae7ab21c9424c833010fdc3ec84a8cbef0a7886d, 0x4233215c4d38ac0ac544590f3fe571c09cb09a052), (30563, 0x41777fb6b5f3a88bb4b95182b755cf3d97a3711fc, 0x51329bd73e1e39167851c45305b2876af2d641067), (13369, v52, 0)], false, v53⟩, ⟨3, 1, 0x2e935ea4ed643b9a5f03ebf2a1d4526be9596a65d, 0x3e19d38691dafa23295a8fee2d1b188fe1cc8ddd0, [(6, 0x26bb2a8ceb98c7eedee87ef4170d1abf057a958f3, 0x27150d002074a5dd39859dd085e238f0aab35084c), (20127, 0x1077818e02ef9a30d93a653e3c3d4ba8dae939f76, 0x1732bcc51790d9306e3b2beddfa469fb4b02497a4), (31658, 0x23d33f4da371935bc5f4823c34a721b47d95a79d6, 0x81b5db2304ac5c4d23ffa7ebbdfdd03f6c1911dd), (53309, 0x198054bfd66b5835e54f64f4e4fd3ec68429b10bc, 0x2e18b3aefff7093f675fa200f0c88b0d2075e5f5b), (26514, 0x277353701316ebe6b1ee1ffdd9a92ee6adcff4f8f, 0xe76fabcf4301b21bc7222fa5ebb61dfd25e190d9), (13106, 0x5fab05371f21412e102098aa264b510a57660eaf0, 0x144696d41a75cf7c033749c44cd890aa33f485abc), (40496, 0x6439193a0e4806d7eb25029b1b434e1486fb1fa67, 0x3aec8e1016d7041337f742de80a5dea2e0332fcfa), (38080, 0x5bbe06a50426a40c09ab3e345e5bcacb19c0cb284, 0x4b815f03bcfefc496eba88ff11896e614ccce4a05), (32412, 0x6437327a0ddb9028ce9971d6f149c2dcb46eccd89, 0x198a04d14ef517cf1195fa648f44172673d06f9e1), (61126, 0x1649be45b5cc66ef5aac3848ac75e63715e6709cb, 0x61d2b90688181d21a78a963bc58f49258854c214c), (26738, 1, 0)], v53, v54, [(2, 0x1b77bb190f483d682ae80e6e452e723fa3df6621f, 0x509c99f611061863cbd58e8666dbc9bac51ac1fef), (6709, 0x2fa1da2093fc8c5a228a3593950a7a0b807a1269, 0x553c36f1b3d8bbcbbc0ee362a1b928dae1f4b576), (10552, 0x27d3b3c5266bf801ec621f208c2af4c8fba955d9c, 0x5203bc3520a4b57a10d2578c24fd041782cbdd8ef), (61460, 0x4909f324fc31546f4b43ec6a9f2dab52fc793ad0e, 0x416cb63b49dd068852491a7f8dccfb48a6ee4b112), (30683, 0x5a327e87dba498f6a9666c49ab579bf1fc7b002e4, 0x5fb223384473386024be72caa0879bf3c2c8fc287), (26214, 0xa7d1eaba523796a1fd3474b75e00502c3a35f41e, 0x2c8e337bf6a408fd2988cd7d9c4959ac41595aca0), (13498, 0x2fa46d3f1f93565cebe5b0b4d88c4d2d7779cbd3d, 0x4ebb709af9bbbd45f6304cefe6e4364681b419e68), (56384, 0x1856ebb21b252fa4299272c89c625e0e1c4e3cdfd, 0x13cfe9c4515ff4a3f6ee123624c72627afae9e01b), (10804, 0x115d7d7f60b08b1014483f9e628002a89299b2264, 0x2c064ab2c683de7231adf7bb7c259e93c6d941bf1), (20375, 0x38fec9aca5da43be96fd280eb3f28814e55b4f747, 0x51a4bcff84b10740bed01aa2d8e2fc0a05d46d1a4), (30758, v53, v54)], true, 0x28f717a539fe21d787394e65fb223304c285afb7⟩, ⟨7, 1, v55, v52, [(6, 1351, 780), (20127, v56, v57), (31658, v38, v39), (53309, v58, v59), (26514, v40, v41), (13106, v42, v43), (40496, v44, v45), (38080, v46, v47), (32412, v48, v49), (61126, v50, v51), (26738, 1, 0)], v60, v61, [(59049, 0x56edf62ac3377180fd86b0ba1af8001450edccbe0, 0x6356795471d572c2a812c024a906671cded9534ea), (4522, 0x60e59503e3bdc78f36230dc3cbab8696b7a54659d, 0x2e4ac2df73024551c36ed57b24a51fd115e0f1289), (45064, 0x5b5be17910db24a6af02828a0e31648924711c8a8, 0x2feac6eb6e55ed00a36d45ecbc49b58146c95580), (50599, 0x1479483a01a3bbf1858130070472c5ba1af23eb40, 0x482e32bef1de527e1aed01a37dbac9bdf6b2b4c2a), (11234, 0x63a17636ecd2636472984cd6d19f0d7540f515e70, 0xcef8ef889aff4614405c3eac992dfc9b02d419a2), (43234, 0x7655794b82b148ef0c9754cb83cf4731037d09f1, 0x5a8b6f4dc4f1623f5eabe297bc20ef18f85846b40), (24164, 0x3f9123889074dc2c67c7968578254cb2c27e8ff9c, 0x1f9c4956c436949c5340b7f4a9712283fec217dd3), (42079, 0x3b7e06e0e7ee467e84a35a6e8bbff706d54c2e96b, 0x54dafae9e979331ec6aa7bca042e93c9fa5df679), (36819, 0x18cabdd386085d5d5d9d3c0d94cc19b4adeaf49dd, 0x342225ac85cb5c87dbb6b26031ce04f3aa2dd036a), (13182, v60, v61)], true, 0x376c854e33c060b8d47b6bbb761a032b487097b2f⟩, ⟨13, 2, v55, v52, [(6, 1351, 780), (20127, v56, v57), (31658, v38, v39), (53309, v58, v59), (26514, v40, v41), (13106, v42, v43), (40496, v44, v45), (38080, v46, v47), (32412, v48, v49), (61126, v50, v51), (26738, 1, 0)], v62, v63, [(31795, 0x23510dfe6cc153fad11ddaac0599f7f98fbfb95ba, 0x5bedcb4b66e43ea2201be086aff11c38f80591bbd), (42765, 0x11098054d80c80ea38bdbeec522ed49ca6ee4df34, 0x5fc15efd6c12577ad0412be53272806a832aea1d6), (9141, 0x113611b1de8915e3da27b29c9a9f0666dd1ab2771, 0x2b438d712d56838580b5b2709e0c480cd4dee3166), (62534, 0x1f2a52012bc518ba797654c5c25d1cfd8daa8f801, 0x312b1d91bfefe82f4ae32cf35e6cfd2068ac6e11a), (21173, 0x58ab717efe72bda613edbd55ddff91735a0c39cc7, 0x19931d312c265d6222df883a47de34668aa81c251), (8156, 0x352c289b9d9131db9786eb9c40c20d8e7227f83f6, 0xd88bc00b41a9b370181de0079b236380eba9a05f), (23094, 0x9d45997977b162a699bed0a26f950531e336c86f, 0x35a64f23925d3b0aec70e020ed202107392ab22ea), (12575, 0x7242cb22862bf7058fa046605bd5456da277ee72, 0x2b98b03d48e6d64372205f66f3ade9c747b6e7ff1), (50073, 0x22d732e04d8865da42b8848e3ea73f1409b5f5265, 0x1635360d374cfe42298f602d2b03dc941bcfc76a0), (7098, v62, v63)], true, 0x352c568055acdbb81534a4edc42b541f9fc242d45⟩, ⟨53, 1, v55, v52, [(6, 1351, 780), (20127, v56, v57), (31658, v38, v39), (53309, v58, v59), (26514, v40, v41), (13106, v42, v43), (40496, v44, v45), (38080, v46, v47), (32412, v48, v49), (61126, v50, v51), (26738, 1, 0)], v64, v65, [(7798, 0x4cf366ca3eafa76f7b986a278aba6765d524f7cec, 0x27d9e4584aa5716e9d9eb24d8db78cc2c35e0cc35), (61187, 0x3fbd535e0b0e3dea0d0c7fc343065ab963abc41e6, 0x1149707c594bccbd2c9f83c816cb6f642ac7c72ff), (14607, 0x5bc52d2c2c284614aaf5a2aa3616d1e12735d3366, 0x2b4128565734b342b7653509ce5c96039737c9899), (42542, 0xe6eae0ebaf457e4a3f6f932872c0d1a07c5b4fb0, 0x2d92a2610ed1589ee1e760b1317e415722854b9a0), (15085, 0x2fab88f743222ae68ea8851a6fa2471de6b4e7e07, 0x6463f6504371c03fc81ef71241db5b3abda926245), (41569, 0x2a461c3b25e7d0d91b282413a1e4c373db90d25d4, 0x475443ef2ed58024793051487fb8655dc7ceb12bd), (34104, 0x419e1165017f83dca4258c67716359c95156f7f5, 0x3fe39a096976285984f8acb667f2fcb6b945a329a), (50072, 0x5be3bad13f6f29e3ea25c3f52e9c4251edb62d1ef, 0x7dfc8c59db6aab9bfe72b314e775d0d61c5f008b), (45668, 0x4dae9bc744d78b7bde8728f9d1ffcc7ddd43478c1, 0x5fcf9e1f22c325bec68ac366edc68e426eea9b8c0), (22762, v64, v65)], true, 0x26362d3579213aebeb9ce261004ab3892c8c7336f⟩, ⟨79, 1, v55, v52, [(6, 1351, 780), (20127, v56, v57), (31658, v38, v39), (53309, v58, v59), (26514, v40, v41), (13106, v42, v43), (40496, v44, v45), (38080, v46, v47), (32412, v48, v49), (61126, v50, v51), (26738, 1, 0)], v66, v67, [(5232, 0x5c7b2bac6a62e274a90efef081ee68f2b4c6ac971, 0x268179a13cb5bd14ebcbcc5550be2577e8a70dbf5), (12844, 0x5df87341b4833396c42a2ccbfea81d4f469c4684d, 0x498142f5b1e9b4cd9d9d2c2cefac0aaa3a9c738f8), (18925, 0x194cdc6c283f4f4697ccf89475aa95feea6f516d9, 0x3cfac2d81ba4cd3e5db67108a2a880850dd52b1f7), (21904, 0x3e32fb6f84ad2a94884ac7ae713e3f75ab7c526f, 0x53c2e744d5ce23bb9a01238b8df73b454f9c7adef), (28371, 0x5d77bb8d39d787bae16280665c02bf24598048e18, 0x8b547ea67d1353db302272605419e27c2b1d2e6d), (17933, 0x405d33c1ab38f265e2bc98c6b1986612083abf35a, 0x1bd8a8bc3c4c09ec4b114bba0aa169eccee31f272), (37812, 0x5fb7f85a63bb4685c04f0d16ee183284d8001b1a2, 0x14a705ec0459520592f01d9833e861cf235672297), (43547, 0x520a713c0f4b9b7d6721b75df904201b53d1256e7, 0x2c656f80edc7cef86bbb8f0398f28dfd9841ee5a0), (59673, 0x21505b03808bb6420df3ea14909156551a9a219e, 0x355f602e00ffc1c6ba4a9f004bf5013d30e1f3b3f), (12782, v66, v67)], true, 0x24b1fd44527261888d20ddd0394c77369c651e745⟩, ⟨919, 1, v55, v52, [(6, 1351, 780), (20127, v56, v57), (31658, v38, v39), (53309, v58, v59), (26514, v40, v41), (13106, v42, v43), (40496, v44, v45), (38080, v46, v47), (32412, v48, v49), (61126, v50, v51), (26738, 1, 0)], v68, v69, [(449, 0x7de531691b6df614fa766dbf2f82da82d82ffcfa, 0x64487fbcae3a52e3724d6f250cdf51bc165d99a05), (50808, 0x39e2c0c18f44316e87ae148284af8151b5754fa42, 0x24e2e09664fbf94772b3758f628762624b82e04b3), (52686, 0x5928e90da93399b9e1a1a2161a1e350680cb8d60a, 0x489548e946feac796e557a8046dd9bd44a409f3b8), (31620, 0x2eca65d2f6666283e7a545e53750b664a81285075, 0x25c762fb7d07988440114d1ae10e6bb379756624e), (12993, 0xd34217f29b51c72dcf768b65687d29e16e1459c8, 0x3413246fa673b2f205d7e2c5e4a917427ac86bb2e), (6533, 0x4db7602b6f0c087f1f8bc0a9aa6e14ab90904aa65, 0x61dccab8c7a72a1b0dc5e0dc433ab5164607309f7), (31775, 0x6296a28f9842899b213be477360f5d3cb28e6a4dd, 0x467508ad773b84c897f09cf6f5cb9820c97ec04ef), (26777, 0xb754da75d3d28135a6b374bcf4812eb775345deb, 0x21b7a2413baca6be0e6787bf97f762555988837d), (24954, 0xd93334468271bd38f03cbc09743237f4f91b314e, 0x1758b8b111ebc87b3682a8300a3af3356058086d5), (33118, v68, v69)], true, 0x55551d5cd00d8a7635deb1161ebb0b5814fd48c3b⟩, ⟨1091, 1, v55, v52, [(6, 1351, 780), (20127, v56, v57), (31658, v38, v39), (53309, v58, v59), (26514, v40, v41), (13106, v42, v43), (40496, v44, v45), (38080, v46, v47), (32412, v48, v49), (61126, v50, v51), (26738, 1, 0)], v70, v71, [(378, 0x448a51bd5e3b406dd5702228ec177e0d7a6a5d289, 0x30f81572f4edc8d18aa625efe92fe822bd49dab11), (56794, 0x2db74af6b9e4411fd4ee0903d868d2a501eca073e, 0x151dd20a170aff6da892303fccaa8982d390f6f78), (55553, 0x36a87370a442f19f36cbfdeb89e5912bbcc20656b, 0x64bd3d6fb2752e4b29319a910bfdb9e79afb245e7), (15041, 0x3fc77398ee306b6671be9ebcd7332151805c8e7f4, 0x520508156ef94f02c044913aca721b59a4430b438), (47046, 0x3cfb82f8f10aec26405bcad8a5e6d31226056fcea, 0x2be53f0365028f29ca5acde88973a367f26d5058c), (36559, 0x4fec10caf52179f0ce22d23f9ac9a32fa6560effc, 0x5f728e8794c8b0b9b8cc5a4e8b89576086b89add9), (30970, 0x4984bfbb9f6f134858f16bfce37ba47be4028dce7, 0x5c3fb3dbc058d500ec62b9d1ee9766487802581d1), (51088, 0x5e123bd3450109711868cef3ed005743a9e4e99b4, 0x581dd8ec472e4af8e19adaa1404ee340e43bbefd6), (60365, 0x763cd2e1ca0607bdf27d4ab14802909ffa9c0229, 0x63551e18b059727e2296a50da9181d35cc82177e7), (63398, v70, v71)], true, 0xd5357ab82ad4ee1c85df73270edc0bdc6479a1a4⟩, ⟨1249, 1, v55, v52, [(6, 1351, 780), (20127, v56, v57), (31658, v38, v39), (53309, v58, v59), (26514, v40, v41), (13106, v42, v43), (40496, v44, v45), (38080, v46, v47), (32412, v48, v49), (61126, v50, v51), (26738, 1, 0)], v72, v73, [(330, 0x1b8eae03abec360a1d8732f4b5f43db57ad3380bb, 0x3302f855451340058701c04f743c83f44e1fd3478), (61573, 0x1ee1746fd92a24507cecd475ef96c456dd18e6d9f, 0x629586caca07da55b1321a08ed5660626ef87ef0e), (37244, 0x3e1ec734263f844d8c938a325592da95828ad828f, 0x13d4c3958d7de2021f898954f016d81efcd9cb4ec), (30296, 0x396470a0932eedcc62c8da154a4784996210af597, 0x5cb31c883e9575450b3deae81391ecfdf9eb186b0), (56783, 0x54cb51c4b42b0216c3227760b0cab10d1a1bb2183, 0x634b5ef3e72a90edd05bdf37f2c248d85172110ca), (57278, 0x4d9f864091821fe833cb8dfdb05fc69c89526cd05, 0x63a3fe0b40c4bcf83549f21b090dab5e5ed8c4bf6), (2654, 0x17a02057761aacdbcbca51a411eb265d00890ac5a, 0x499a9c734a65163c8a63fe0379e844668be3f7e9b), (1809, 0x4407b85f72f2f43f4853ef423a5454f591565dbff, 0x612cef52f91934b728724ac3ca86522903f0f3535), (62751, 0x2fbba570a1ccf483674532ae5eeb0bb72de0dc4c7, 0x9d0a5009bb3c7e09ccb7474163d9a9f34b951083), (33970, v72, v73)], true, 0x22c5aa1a6e41514cdc11381cc1591ce1e45a3cb35⟩] rfl (acP pr_0 (acP pr_1 (acP pr_3 (acP pr_5 (acP pr_15 (acP pr_20 (acP pr_47 (acP pr_49 (aoP pr_52))))))))) rfl ⟨⟨ltB rfl, ltB rfl⟩, ⟨ltB rfl, ltB rfl⟩⟩
lemma pr_234 : Pr v74 :=
  @pc2 _ v31 21 (ltB rfl) (ltB rfl)
    [(v31, 1, 2, 0x8a9e18db12288ad770f79d15cab5d455ede431a33)] rfl rfl (aoP pr_227) rfl
lemma pr_235 : Pr v75 :=
  @pc3 _ 0xcf3be57be60250 21 5363306005629056 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 4, 19, 0x2177c646b3e96f5584157609c753d0f726385390b8), (3, 2, 2, 0xb272819974da00077680d5cecef758e0ba0173203), (5, 2, 2, 0xaa565bbe9a4ed32e68b127031d79ecc96f265896d), (11, 1, 2, 0x2787cf2ac9f3baa3a3996fc85f169d8b835cee08c1), (41, 1, 2, 0x169c2d3e66bd601423464daedef646f53c4bf2271c), (35927061463, 1, 2, 0x2ae48ee2d13f742559a4965e9f126ac09ef65db6ec)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_4 (acP pr_12 (aoP pr_165)))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_236 : Pr v76 :=
  @pc3 _ 0x2eb6fd035f14ca0 22 0x1eb8ceb56691516 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 5, 17, 0x863458a437c34fe29761d893d41031700042dbdc9d0), (3, 1, 2, 0xa3f78625dbcfcebe83417d04b3e59fb6bfddd70152b), (7, 1, 2, 0x5c51a5dbc146bda2f5725774a19b49b6b56cec75593), (11, 1, 2, 0x6dc0ab88f5fcf5508fa8fd9fc4bcaa02819c5efe897), (19, 1, 2, 0x20a21fc6960f0f040ecf71fb13df8f4064bbfa9b8a8), (127, 1, 2, 0x59a809053ddb622179587dafa65822e3ea350efdcc), (11794919231, 1, 2, 0x5a78149301da5e47444f2880eafb5501cf4d61b2291)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_3 (acP pr_4 (acP pr_7 (acP pr_26 (aoP pr_164))))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_237 : Pr v77 :=
  @pc3 _ 0x6ee2ad1ebae87e3 22 9033887823163338 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 1, 2, 0x133d94890b911709aad7854b92c02d997ea5e18b983a), (13, 1, 2, 0x18b84348d4e93146b29141099d55759c3de677c32742), (0x2d7dd0dea893e5, 1, 2, 0xc62c17592662529a7499a72c5d88eaa37c1935ebf6e)] rfl rfl (acP pr_1 (acP pr_5 (aoP pr_195))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_238 : Pr v78 :=
  @pc2 _ v32 23 (ltB rfl) (ltB rfl)
    [(v32, 1, 2, 0x58e8d46033005c3964183f02428462d990f32b3aacb37)] rfl rfl (aoP pr_228) rfl
lemma pr_239 : Pr v79 :=
  @pc3 _ 0x1f1a14d207ca78c8 23 0x16671e4781e57184 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 3, 23, 0x2ef05c36bb2afb491b2351834d8a80497098f6a6b5e1fc), (3, 5, 5, 0x33face24b707f8ca4ae274dbf269ed3cdb1aae8f7607be), (7, 1, 2, 0x2aafab2bdad2dd47ec7bbaf0a837b25ba96ebe24da46b5), (11, 1, 5, 0x1f5c551a50fe03fdcb600f2f799be564f7a69e76a03ced), (17, 1, 2, 0x2a7578173aa14926c8237deab5381dc3ee40134db7baa9), (37, 1, 2, 0x1c95d3f995914a83458738cfe739d1c88242e169591c5d), (97, 1, 2, 0x2e92a508b8d9647b0bcde00d672b2675c2fe9c533ed7d0), (1123, 1, 2, 0x5a3acf5de1183528d22d5bba77e0aff994f9dbe65449c2), (218513, 1, 2, 0x5b69f08bc7a018bffde3d8b9b906815033f21b3e06c8e8)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_3 (acP pr_4 (acP pr_6 (acP pr_11 (acP pr_22 (acP pr_50 (aoP pr_102))))))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_240 : Pr v80 :=
  @pc3 _ 0x750ff95d85f71cf6 24 0x47c9c355240207da (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 3, 0x887f67d35c0f18463aecfd39566adbe22b5eefd1d958dab), (3, 1, 2, 0x1b28074d7aad4584c3f1d75cb1918ccf088fb10c6056d75), (7, 1, 2, 0x580eba6367c05041762d6252d665c9e905f3e88380ee6ca), (23, 1, 2, 0xdda05ddaac6683aab5fd747fe15ebce71734832c607c0d8), (43, 2, 2, 0x10c593e4f2ca1c8ebd0c0ccf8f2c81c96a63f8e81f069637), (1453, 1, 2, 0xa4bb6ea94a56a222582ff01870f3cc24172c27b3dfca3d8), (3250255669, 1, 2, 0xb7bc1ea06249d385aaee95622390eff02dd83f2b1189c45)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_3 (acP pr_8 (acP pr_13 (acP pr_54 (aoP pr_159))))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_241 : Pr v81 :=
  @pc3 _ 0x2f6d00e9e8432bec8 25 0x1127a7d85e7fba123 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 3, 17, 0x92654e260c93d6db453baa43485ddde3a2946b21b8458545c), (3, 1, 2, 0x9fe68e6c70f9bd921e164289d4fb51a205967ef996aa56788), (5, 1, 7, 0x5f4311f6959dd2bc8097330f8caaddb06b6d64a5491d0d48b), (13, 1, 2, 0xbd522f1f323207fb9415de2209301270572cd288a2cddd1fd), (19, 1, 2, 0xbf98fd63aee9865811fef9cd5392e424c540c5c2a8b72b973), (37, 1, 2, 0xae62e88c43b3e1259212e645518df29a3bad21b6bddccb2a3), (223, 2, 2, 0x64b2f75174011a9c9b942a623d89becfd5d9c2b0119ab3b2c), (1002593101, 1, 2, 0x8fb9d58bf1b539f7389d092dc3d410c33577ba1b59550322f)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_2 (acP pr_5 (acP pr_7 (acP pr_11 (acP pr_32 (aoP pr_155)))))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_242 : Pr v82 :=
  prime_of_morr_sq (F := v36) (d := 5) (invD := 0x12379db7711c20eb149b1c5c073a6202e98ac78a84ede6569f813) rfl (ltB rfl) (ltB rfl) (ltB rfl)
    rfl [⟨v36, 1, 0x16c585254d632925d9c1e3730908fa83a3ed796d26295fec47616, 0x16c585254d632925d9c1e3730908fa83a3ed796d26295fec47617, [(2, 0x16c585254d632925d9c1e3730908fa83a3ed796d26295fec4761b, 0x16c585254d632925d9c1e3730908fa83a3ed796d26295fec47619), (55472, 0x17278abe0d5332f6be58a7a26f940be39f61cd3c37142b3ad66f5, 0x2a955cfe7ce291166ed6968205cd6e25f2864aafc040d199498aa), (42153, 0x984e631f667680fc7314c600e71ea6be1ab5852f69b5c265f239, 0x98df70a9075578aa0587b1c423da4d8617fc4c069302f640c39a), (44133, 0x14962618ca857ead671db4030ca864ba9874f54c089032bc0f3c0, 0xa9c16f050cce7cb63b0c332294158b1e75df878f80749c4f004e), (9403, 0x512f7982d7af24de15a74660e54ea407dc618032749c4b215cc9, 0x9950a4c79f5d1db6fceb99b18352aa7dff3038dbd7509f2c81b5), (14396, 0x1faeae7a462e996df4cd90f8be854fcf3e7ba347a6084fa2e962, 0xeb1b769e3a5590ce34884bbe4755e36f8d6823ed2f3016aee3f5), (28257, 0xc7613dbb312f6ca2ed0c1ad2cb7aa8f53fd04d04029588061845, 0x1419f3ef1eedbdcc741c4e4903b717d22d008ccafca256586b247), (8479, 0x195c2fbb6f46695a6fa683c48fbd1bcd14dcb29b8286957f5b98, 0x200e9274d430a5c79a7eaffd3a25afa35e018265041e93d318dd4), (20596, 0x25ef6b942fede0047b1cde06f31fdbe2a35ec17463c76328153f4, 0x2051efa75f2ff30704404eeeae5c819e9dfeb036e214d299d7963), (32175, 0x46d6ef01b17c1721eafc48de5c7c628e5db712586045ec3c5052, 0x28fc0c1e36a68f7549e8b953a0016de6c9f4d772a91e44d276c5c), (11684, 0x1a5a60c80be572b2df8bffb5cb8c220f678347a9b2007d4b87708, 0x191876ea8b6f473074a2f14020d5c78188ecec83845a8fba1d989), (50475, 0x185ec9377a57e1216a5661fd5d270902e175dea7e5a684197acc2, 0x1d3235f9659699dd44f72c3918e108a7ecd2e15dde20edf9b4bf6), (64904, 0x28002ac57a21212ee73169b447d7e96d1bd8b9d591de7d500105b, 0x1a098ff83b5d1dc374adb75d03fb728e56955a8e8190758ae5b3f), (60464, 1, 0)], v83, v84, [(271, 0x22b65a81859d96c48a717900f0607dc5eab412bf80528b70b1094, 0x14b42c65c5cca78d3c43cb59cfc5f1c3ad9e7648f5929808b71dc), (39012, 0x194d6c47da8dc18ca97945e758f83aad43f45ea2e2775727404b2, 0x155e328a2b59b11f83334fa4583b873e68fb72603e82443775084), (55219, 0x133403c52b3049ab7bbbad36694daa4da7e9a7095ac8f19cc7313, 0xd6322665f2904761d6586a312cb4236ddf65b59462c23de3b6af), (23344, v83, v84)], true, 0x10b754894d7b61318b909157c8ddf042d5d5d649592d784fe272d⟩] rfl (aoP pr_232) rfl
lemma pr_243 : Pr v85 :=
  @pc3 _ 0xcc0bf14b9bc27a704d 27 0x9e88f78f304ad0f35a (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 1, 2, 0x5a358cc07cd0ea2428de100f56f7da3f795907eab4c6d9b9fdf9e5), (31, 1, 2, 0x80f8401f5fc3868df06de243776e3d70afd64378455bb23d381be), (2957, 1, 2, 0x2a5e5f257d373c73bc5e0b9abaaecfab0d68920991778214114e64), (0x30a071d5a25eb5, 1, 2, 0x29ec0378fa1c521d351adf13d336d8d3bd7f998589f94ac74f9176)] rfl rfl (acP pr_1 (acP pr_10 (acP pr_65 (aoP pr_196)))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_244 : Pr v86 :=
  @pc3 _ 0x14f65d8bdf3e2e52572 27 0x471d0b2008b4aff2bf (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 3, 0x5bf87f32ceac26c9e14e1ff65274b38daec263deed2585ddadd3a3), (5, 1, 2, 0x6d5c071dcce5cfe442f3b7d5bedcc62b69d33b6ac3c68ec6dbec4b), (19, 1, 2, 0x9788371862f97501dff9a9c05f109b85686e585669df8a08adfd54), (17807, 1, 2, 0x30a0243146151f331232f349a365d1537188aea97d17ad42be2d14), (29583121, 1, 2, 0xa1e75328e87d415d63703896cd407ae388d546fb56fe3ee593b62), (61814681, 1, 2, 0x3c623237317263e48f785db6f247cb8296f1c4d2b4ce791341763c)] rfl rfl (acP pr_0 (acP pr_2 (acP pr_7 (acP pr_77 (acP pr_137 (aoP pr_142)))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_245 : Pr v87 :=
  prime_of_morr_sq (F := v86) (d := 11) (invD := 0x2e8b52ed482016b44835cfc4622c1fd32a8a4fd7541f2e8e57057c3d19e) rfl (ltB rfl) (ltB rfl) (ltB rfl)
    rfl [⟨v86, 1, 0x19996d9c1ade72e327b732459c651180f0ff45833b112667e30fd1219b06, 0x19996d9c1ade72e327b732459c651180f0ff45833b112667e30fd1219b07, [(8191, 0x4c841d1c718fbdc186f1b79511ea92a341a6d75eb8f89b29131cb85b31, 0x8819028dd2ae8e8ca9d72d8f9ebdaf63328c5a36b984d9a0a9da99430b2), (51459, 0x6ddc89a2f262039bb666bba5760c9b1a5ad5be8cb4202c2dc1a2418d7e2, 0xe0ba0176ed41956076e7edd307e53181f95bfa8cf02d6b5659f064ec0f), (8598, 0x757e7dd0746ba38f1a0648f627393527cf910c12bff2a3353431d3fea0b, 0xf3692fa05725d6e52614999758c8aa883f3e301c2ee7e8be01bd168c000), (3995, 0x1ccb2c751f53d4198a71782f813b57bf3d643fa6bf8ffb7610d03bc9801, 0x1d23e7aed9578c1fdb693fc8ccb794f5643588cccb8f40dc52129e45a757), (61860, 0x1911eac5cbff2c84b09d6e2ba34bfb16db8ba39543af2187f98b48200393, 0xe65b6dd5e7073acef3b47d29aae4ed0e986e0ced8e1f98236235a0a9f89), (65239, 0xaee11b2bba2ed79b2b08b307278319e4b2255172f669fa316c7e7d8fadb, 0x179c99177cb422ccf830d526f23bd6cf5aae5f1f3005d439494789983dd0), (894, 0x3fd107c9766c7d90a0ad575499aec6fd378b5869ccf2e871b1d79161c3d, 0x15bda55bd4ecd33790909d5cd4ea067092c16ed0e24eb44d2bb6a95d83f7), (21985, 0x1281929cfd4163d288af23e46f9e5c0afced4f4695fd4ed6b66d5a7cf7e3, 0x9b441a3e8826a6ca54a8dcd2a33b66fa89f2d45db925cf28f3949b07d74), (11583, 0x81e8701a025701a824af6ea9dc78050aa02058e1340308e00e2f7ec7fe9, 0x12b2e89a135f8334486b793d21fa840b23e44579214f600862a4788b1c9f), (5860, 0xb271e1bb4f3f18b12b2417132a50656f0eabbc814f3f225de54f5362560, 0x1127f08430a1cfcd76bfbef828d4e04317a7753e5ab21c549ada1ff6b2da), (2517, 0xeba44cc150b06e7bfef08a3a95cbc4e3f28eb903af2dd24387c01fb0633, 0xd3c4c92ef13fbaea350463bad28c11f56fc2f96374564bba17185d72069), (28673, 0xda5636c8091ba62829084586e95270883bb341257a2431dde74306a023d, 0xa6b9632d35c2e970cdb9c14994a41507c800f99beea142ac00c6abd00b6), (56275, 0x26a8146ca796c5b97430ec0c1f74d4024535c829b17cb38f27fcb3613e2, 0x1a67ffaf1196c25c2ba7500f19ca91360197944c92d5648f22dd318118ef), (50538, 0x1fba8aadf9f645099f58a8bee895b6f1580cf87f80506b96b4c214a3f5e7, 0x9ea5fda4455e27d06631a275ba430df596fd10090bae4e4cea9fd04457d), (458, 1, 0)], v88, v89, [(44, 0x9be030a3adf9642f300501002e35775e2472c452675c2d7711bdbb0df64, 0x11f337fc8656bd50dde0fcfcdf05de91924959ff1e42ca01a1f62957c54), (35046, v88, v89)], true, 0x1dbc69cc875b02bd43aef947ce0e4f22229747fb3c3a140002a1588f0359⟩] rfl (aoP pr_244) rfl
lemma pr_246 : Pr v90 :=
  @pc3 _ 0xd39c46c19a4209484a4b 30 0xa33188a3b24af4105210 (ltB rfl) (ltB rfl) (ltB rfl)
    [(3, 1, 2, 0x46915de0d781d28bffdbc5fbade41df8b099d45eaf8f12f688719c1e7127), (5, 2, 2, 0x2b5b680a7a49393c37f0a0229c734d463787c8ce2a0eb3c10db84175d5a0), (77787881659, 1, 2, 0x2b1039963cb9a03a3ff3329716d977dc023d462f0cf4b370d22e9adefaca), (171286683251, 1, 2, 0xb422e12f7ebfd4a7fddef7c2c6c1ece23953183f97933e4ab602347817)] rfl rfl (acP pr_1 (acP pr_2 (acP pr_168 (aoP pr_171)))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_247 : Pr v91 :=
  @pc2 _ v82 34 (ltB rfl) (ltB rfl)
    [(v82, 1, 2, 0x2a01f091b4dcec3708e44b4efb8420d4611529ea288e48251595bee2e88d1c5b7d4)] rfl rfl (aoP pr_242) rfl
lemma pr_248 : Pr v92 :=
  @pc3 _ 0x12e43bd13259ec2b501dbf6a 35 0x113d2cb91456cdfe6d018c93 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 2, 0x61ef533a26c7c8ad77fb934b77ec808708c28aed203341462558a2cdc428b50b2bcf1), (3, 1, 2, 0x5198617f62783c4d39615953f1a1cb8138320ec870eb197f7c68d0ac0dd04d0f9a3af), (151, 1, 2, 0xd48cd9da49a83cf7fa0b63f7fea63f893ad4fbb6f5fc6158b639f83636b2b6b730b9), (504608960771, 1, 2, 0x83cf15d89efb8391c6a62e1490936c1c23bd9421ca13836b355a3f28abed656c38277), (0xba1954f38bb, 1, 2, 0x8c8987143e93d3dd3e7bd45b2d54b22773fbb6946845842c5b76dd28a81b839bbb5a8)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_29 (acP pr_175 (aoP pr_185))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_249 : Pr v93 :=
  prime_of_morr_sq (F := v90) (d := 3) (invD := 0xaf684cd49c3df607c1da84579f4c2b65ccd9c3f47afe504171364a3be5cdf8e132c4d4b9b5) rfl (ltB rfl) (ltB rfl) (ltB rfl)
    rfl [⟨v90, 1, 0x1071c733eea5cf10ba2c7c6836ef24118b346a5eeb87d786229d16f59d8b4f551cc273f168d, 0x1071c733eea5cf10ba2c7c6836ef24118b346a5eeb87d786229d16f59d8b4f551cc273f168e, [(263, 0x962920a8257cffcb1333670b5bbc42b1c2c1e42e629d5dc767a7702a64a289b45e1d0ae2e2, 0x53a5faac819345edf11c3e99c9872c9c0c14888d7a0faeb9e13299b302670ce7e8fb8f98d9), (7283, 0xf60ccd349d683cbbf80004dba27b5e761fb5fdf32ee3854d76406aaa8f1ad8641f0699cc4c, 0xe7da54139b262974f711594328df35ebf04cc16720c9988925aa04e296fdebd5ceb33f2bb4), (16106, 0x112e7bb23a0a897170a82a6766b8ebbbaa5bb2cf4da730cd1653428c3772f511d1da7ddcc1, 0x51c4112587642c319341bc368daccbf9f690e87e89ff42d492438785fd7ac3a45f3a5565e3), (23793, 0xab7cc5e14c2bb96cb69c38ecffe212d93bbe303db0c187dc41b39d27a3aed05dba1be8b108, 0xe75b71f6234d4668742a407eda7a5d9844354d4b22f348a4648274f47def1ddc6b2a1da8bb), (2978, 0x2d8ba318744f8b79818a1f0925c6b65ab2bf236bf58c7012b6db7eb26051d96443462aa31a, 0x51e625ae8fcb1701696aba302b6afa316a86106a8578a2b506be8ef3dac9446a9e4a226e02), (51142, 0x9c7317bae895819b786c6e07a115266750eeb5f79f07dc2a3f0f0c5f7c57fc03de81033b90, 0x31c41aabac3582492b87501a5509e072349090cab48fb3341ddf69e7d25f6557e476e6ad00), (33646, 0x7a0c58a081a38f1ab946155d4908e9a4df9a8d6f75993becedd7997c83492caa27b8a20ae3, 0x6181d1c21b6a0efcb25ed3fc367538191ceef4334907090c894a31c8e8b0b10a7b824ce1a9), (62017, 0xe7f014bafdc19c72da06964f5a0d19d4fa097ecf0732aced487fa1faeaadadf407c6d99bbd, 0xc27cc35729271ebb12d6c888e7cee257b6bc7e82ee0bc46597c74a68dc9fe81261fd318518), (6323, 0x8af4976f3d9b6e8d8e7ada39775615e394f0802fa24e8fbab38da9f7e4d2b8db5e840a2cbb, 0xbb120c493f57d62698db4508d9f43c7f745931a5782b51e5610e90c0d8431d0d0879bd56c0), (18085, 0xc7bcba13d0dae46f91051a54966f649c3fb4ade42954081644bdb00f182c9aef6e81261da3, 0xa16e1762de76e04f8b96e50f8d8adddd245e4ef0276d4189f0d21054d2ab075ea4c610162e), (61112, 0x12ccdd7d579d9549a5da66aa4281abab7a0de50824d566ff28cd73de25178e73b4accfdc36, 0xae92c19bed4e3b8bb6f8498099956383bf8189e7e832e8e172bdbef3e90f4084f4554580f8), (32120, 0xe7e8d9b20b8ef032589476c8a6e3ec688788ec25ca20140fa50bbe0ccc746ebe17a94c80f4, 0x98c51bfa8aa7e3a5bebf783138053ce3a0770cb84576568a52be9c4864b758c700308200d9), (25129, 0x89b6244f0ba4f1752c09f263cf61723340cf350601e0c5e087c862597fc0ef75f2e670351d, 0xad5608b81e6e1a3d69758eaef130151c4b7c73ccd6b212eb11130571bedabce23ee9789913), (53615, 0xfe6c5f34ceab098d4d4427ac63bd137a5660735af2bc837cd73d1feee988e2da508e89b912, 0xbc2c5bf2b74700bf720ebe85d6b42b9d4e5d584eb7efe9d506df6bca753bb3ff201bd28d66), (23000, 0x5fea0ca691e82a7594059b257cfd38f16b42de1198d8e2cb33b46ea344a9ce2e6fdf58bb31, 0x1538106a746bd6559b37fb5ac0759459c58979f6aa7d1ed8c389823af068e6e51dcdd22b43), (46325, 0x9d6062f6d45bfb445d937a813bc852971bb3bc77f533ad9b21e203fb11da1b0fc44db3cbf0, 0x2fc6c7e0a71272e8688ce7e5782ec7ed4696f0a47acaf62dc97ead28ae6ebdca66d72f6573), (20940, 0x11838bbdf940cc03371809ddbae88af196a5cd1bb2acc2af5d870549ef6e19964cfdefb1e6, 0x22678aa71605ca0aac2b964d16571139e1ed363701fe3a0f917c0ecb796fa03134203fc1e2), (10047, 0xdd1681f4644f751dd3bc314824234a5a6800c6d8dc6b6ae0ee2aea879dea4c1d57a6a3dfbd, 0xa1928c49637cdbfaff635a64346c4c61ba592056923047116d09d1408bd415238d97c42cd1), (5776, 1, 0)], v94, v95, [(649, 0xc71318a60bda751a52942cc51691d399cda904b8f7f497a07a41c6d23113480ea19bd94ec9, 0x1879814ed890590b11aa7ec256de191e01349ef657d6865b80f5e24005db888014291a3e6a), (7474, 0xd8a81d6c470801b1eacab408c93bc01a1c5ef2c6db7c3433ff54db9db91e275dfae9f72c2b, 0xf84f1ca80c7cda7287eb2316666926ad403653e4c11a0eadab3651537c8f30d16fe6dea971), (3508, 0xce35e7212d6975e52335c881ece96334381cc8bef3646bb7c8bf3334997eea378c6a75e3eb, 0x26b4c3782e49624e0d4f6fd0b86329efa13a98fea85980906781f0a6428f69530f68a3d417), (14864, v94, v95)], true, 0x5dc69942ad5bf7e6e9c708ebfc99883fa01ee11b13cf8d62d03345dafb707046e813b78fd⟩] rfl (aoP pr_246) rfl
lemma pr_250 : Pr v96 :=
  prime_of_morr_sq (F := v91) (d := 3) (invD := 0x734c014e3c160da5ccd8067505b5a888340206b773b64ddffb597add43573eba37acdc9a536b927f7a096) rfl (ltB rfl) (ltB rfl) (ltB rfl)
    rfl [⟨v91, 1, 0x159e403eab44228f16688135f1120f9989c0614265b22e99ff20c7097ca05bc2ea70695cefa42b77e6e1bf, 0x159e403eab44228f16688135f1120f9989c0614265b22e99ff20c7097ca05bc2ea70695cefa42b77e6e1c0, [(21, 0x159e403eab44228f16688135f1120f9989c0614265b22e99ff20c7097ca05bc2ea70695cefa3b4183c53b7, 0x159e403eab44228f16688135f1120f9989c0614265b22e99ff20c7097ca05bc2ea70695cefa3e68c453630), (40512, 0x15510d9e535a918327a7ae481e32e74fce6591e4b7ac21056e1f8286e6c1cb452e6fad157953e14670f308, 0x1eb08db4ebab2fb7e83742e00efd0f98aef8d059e1c1be4ce8e1c8531d2393d4ed4633504549fa0f01336), (16043, 0xe6a92967ed5a4bb32af997ae8a6b4c872d1e0bfdf58f2782ce7960f3841fda6b0970352a9d2ee019293fd, 0xce40e10506f9b167a0991b92c7ac506e582c988424f90e40ac8cebfd432234b1839203f38c604085a649d), (17442, 0xc1e73a512c0f96acfef5359a73d221228d50d88c751227ce477d99351eae221d1f015833e00234ec038b8, 0x1047f8a8e488c1b32754e8ed3d4cda16ef7027c76fde3ed68c621de22ba40be9673e442fdfb451d5dd60b3), (36630, 0x312c62418b46215c2cd2e360c798937d7f7539b164c5aef2981159f2394bac5e7db12b24a8719eb5dab2b, 0x37096fa3999d01c375ef227272437d8123eeace8bd91d9a2a3bd65480a0723bac07cc588dfa55854c5d47), (26753, 0x2ce07fa40f5d0220773f32d276f27c943d57d23e65d624da3f88227a53aa51eb15b58553f24dd684bce65, 0x72f3f120d64de4cea5bef6413dd58cd924bae38681d3eefac8f1b84375447c20c20e4418ac422720a3a96), (13809, 0xc1ec336f14628c0eea081fd97a82301977afc63f958212e4820a757d633b9cf78addb00fa79dbe2ee4a59, 0x1149e45edab97afde41850e9f7662f2bff88498540c6c1dcab306ac43ac999211d22baa03e36a24c40340b), (4623, 0xb47bec8a22c2cbbd6fb592508c23ac25920e93cd5a6c137b332c8dbb27f1b545b81d6c465e1e0f93e24a3, 0xe49867ee06879fbc7f8bcd1bdcb045865a0b6a59f57f442447662da4e29d98891bde01b52076186cb70db), (39305, 0xaf3202366778007b24da7ea839bcc289a02e97bc5b00711736f8382f45a2b0e84c16e18e7c553ca2a37a3, 0xbf6795fb788828f96af7919d99c998ec1bb579865ddb43a48c110354c5973e9d908b9987867089e9fc83a), (49249, 0xf608457cb527bb34d1b4957c2f57aa2d0b3af05278297382d85ffb72927db7a8c5888c90da6ddd274084b, 0xc60eee460c23b5d13b8e27aa78c1d20bd09f10b676ba18d319ee197def31417e24d6a0398bdb413fca8a5), (16997, 0x1109a1c4ee548dfb20e8a4faab5061b57b88a02ea39c3372fb2ed15292cc9804719450f0cb6e3079fc7078, 0x63c1a9e7e436ddcba5952cab68a43f885ce1d6b181481138355ea81785d0c28ac8db424c2b346d0195a25), (45614, 0x122586297325e3d4cc8323a9a50ae215ebaa3d544d4f009f6006437b585eeedfc8325f1421f5341ed3b3e2, 0x7db71e136c12a3ae1a75750685f434060e53ffce8890ec9642cad91afc268d2645d3e9a6c4090f0a58ac6), (39423, 0x13c8f65f69577d7d899256798b687d3f1cea3678eedfec20c2edb0f8a1211e738ad7b4a478e139743bb699, 0x8899ffffe022bedf9506e6af20f4f805222cda12f644d43d031cbc72e71cd200341c328e254a2848b47dd), (8391, 0x1f4a07aad929f22ef9816636b7e8c322ceb846356ec8e48fd87024d6ee5681b1a6c63d67c99cabab9684, 0x13070e8077074e9e511e73f2838e85b49d8633373a0d5a2da9964ece1a567c61628254b263ae04b931301f), (2428, 0x57d3583781a7b199ca5d45aafce837a94a7c1c4f4d6b4a08fdcf9930aa561d33d1b8de2bd130b5504bf2a, 0x9ff029cded5bb668e763334ab7c32736331954181b0196232ab74dc0f6f9f4a34bbe5c9cdc919576327c6), (41051, 0x62612b6384580451e44f52caaa1bc0dc1464f002451d230133b12f43e098e01c3aaf4e842552bfe89c8fb, 0x68d3dd46723c2e725f3dc585b7452291dc32a0a75c67a3d0ae1cc6bf473627e4bb40fb100d55fbbad1508), (49898, 0x73637e4fa63f18f072a03cc9c6287d9bda02079925b397fb9d39821b3210d6e6b798e15cef593a650350d, 0x13ef0efa6616dc3294bd62ebba9c3e8e45d0bca922508d2b78107ab757cc8bb4677bf291593320946f3e6e), (28777, 0x488736c3f73273ee1b0892efaf70b1913a1bbf4013fe6d07307dca1efcd25b39f09a5e2810a7dc55f12b, 0x11fdd45f5ac93a86cadd06ac97b174d621ed2c8dfe4e51ba18c679e1cd0c70c5fe32c08bfdf31fef55a195), (23791, 0x158b8e9a72f3962a9b3866d12d4c52fed2e945ee6f4cc1144d21d892e56bc5c71335fc08991da0a9302639, 0x1005e69f551ca27b18c79880b89b81937a0ffa2c7c4b5fd890a12cb43e3ce34f5fc324034989f1fa0706eb), (42027, 0x1291ed87548ad35b0636989304721be54a4b46e0fd18ade111ae6ca6df4d2774b6c02817e2bab5b6ab3b0f, 0x7e748ae008179926b443a10282606f5a3f57f31abe58481870047162f4b39a9352d66872ec39745e23016), (30694, 0x2b9c9909c21fbd0607391a9a58bc69c329ef10b6841a61095ed6bc9f3de1005df1b57d1e980fedce3b40d, 0xa03118d9c632503631ecefa80d3aa449219cca2211270c4629b5dec3650ed8079542ef97fd3009feae495), (57794, 1, 0)], v97, v98, [(307, 0x10de8af2f820a5e90c04fbdcf70b70a9d6fb496c957fc0d6dfa2390d114c9e72f715bb315f7a6be5eca39c, 0xe038bac6a69b8f7f847c191b86afed765e068ba43bebb1d71fe39ab1828854a2aff9cd79d01f62da7a91c), (20803, 0x123c0b77ab00f4c75c551ca0b1adc253d504c49f1db0594a22b42523d2a33ba3603d05cb9f39089f7c256a, 0x116044e0ce2c0b1054d6a7a5155113259895110b1b64d44be32302090d32e2d31842373d16653232b9cba6), (63130, 0x101f7ddd353ce0390889699d35e31618dcb470345a42ffdd31e40128dd74d79e0562d4a95398b87f03ddf8, 0x140ebee7a5c0074258a2293c0f0402b8922893e4f521dc0eb7c25b1381eb077263cc1dfdc97ad02e02383d), (11462, 0x4898062ee6fde2632900951ef60a1a9def31c2002b38e8fcde706efacd16f67964842149c3a59281739ce, 0x13f3908a9c11511de8ff8069bd908bcca53170ac634abf3b05fad614e1aaddcbf47489baa758e3f09d6e78), (50230, v97, v98)], true, 0xed50b5d4e93204a00a9b824075251e38af7f8230a15eddfbe4b69e133f0c7cba4a0e948ca4505582be75b⟩] rfl (aoP pr_247) rfl
lemma pr_251 : Pr v99 :=
  prime_of_morr_sq (F := v96) (d := 2) (invD := 0x25a9b3ed2e60b435490a111bf9fd772d7dfd2971ad2c6d304a7b1ac2871f5fdd946fd78fe98003bae43d4e3e) rfl (ltB rfl) (ltB rfl) (ltB rfl)
    rfl [⟨v96, 1, 0x4b5367da5cc1686a92142237f3faee5afbfa52e35a58da6094f635850e3ebfbb28dfaf1fd3000775c87a9c78, 0x4b5367da5cc1686a92142237f3faee5afbfa52e35a58da6094f635850e3ebfbb28dfaf1fd3000775c87a9c79, [(19283, 0x34d8048e970b1f0e5f4a252178ae0cdd6047fd1de8f179467a44294610c9e161d41245a66b99d07e63ed16d2, 0x316d117ea7401d91a8cec6f017d7cb304c901a621c1bd58d18186b2ef9d11d628fc3918960b577135fc0fd55), (26586, 0x3da6593dea146b9c958bdbb303b53bfba3c6b397db79481f5a5dc3de52399ff4abc4b46f81a46da35ce5601a, 0x161492ab622513c805f70660ddc729d56463e49950422ca79bff3f96be2f0080708a6959fe675b0a1c4ffb59), (23745, 0x2d57bef1671ac8e849fb64962d18226094f7996d4e30d9afd2fde5f20eb4d690a6a094931e4e0069eccefe44, 0x1ebec58399bc0a5cdc477e8d54689b8930399525b9abec53ca44d57ac25c9411fe7e60ca100b624da72ddfc3), (26730, 0x27df02f6f596bafac44efa008f5360bfe5fcca9cdfce73f2da0927472d130484ee361a7a80d9933ff4252924, 0x4a916869de298c441eff97a31b3373a93225426b5f6135183b614fc3394fabc15420361d8f68f6dc4226b82), (37396, 0x33debc0bb4ad965af5ba42f1368d4ba03dd8263cf7237e837c9de0774806b3242611f933b5a21bf79dfb6068, 0x4a6151d81bbe13e1fc20ac1bc70fc467a9621290b8d0b35eb1c866324864dc383494936642c9e07022a105f3), (8759, 0x3f927931f47e0be6752d7319486eb473e4de2b5f4fa7fc742ca53ebb906f9955890673bf94d7ecf67f2af6e8, 0xcf1e4a630c11978d81c44f8105dd6508d28f05c5144b12076bfcd190182720806d97d289ae21277c5acea6c), (62458, 0x16570439f130f7064d538b452832097e0ed706a1c5381e821a9df88549c03383e10f63c3296e438fd2f0fbd4, 0x5469d54627c03293f7cb8368cfef934f8d37f6207c40cbd009eaa66c8993a1348999c94a722c6c918adfb26), (61018, 0x3a1cd543b4f3db6637b4645f17480f23abd638ac553e11887b4591abc4b487ad99dd5145af124c5ac597640d, 0x3d65210de9cc80c5508ac24bc01a4995177ace85771325e553c24809eca4a067f38299ae6d4ad125da04ab47), (64506, 0x3d85e2e46b8b787c52e2c781d6b0494f409c06b3fd1ae16f9be370f340d5469d81f29aa577c3414cece0baa6, 0x268ce707a2ffebc7155f506c3d7ee256be61e0bbb3508cb8c95dfdd8500c35896fb9a12a1cd6924d9078d32c), (21219, 0x2050659799af18ab4b02b56516d71e4bc01ac42da02c7af85b168d0080f9699ad2023cbc662b74631bdcb43d, 0x26230f5a23c5001f35ee32103412a251c7c9c9dc6f48451d0a955d0cacc6e423a142ad642357ff1f31c3dd9f), (23128, 0x47071d5922acffc7e6b361844a0b5a895a93d8f26423c9eb8c89be501eef3810fbccad551ed4e9320658dc38, 0x3d272fc1c7cad2609e91a2598ee5115bab038484b9900de9fe70e28fbf46a3b14b26561de070f6a84e378af7), (55904, 0x2fa4887e4279a0503cc582f36d04067f138b6e3b2f4a24faeb08f74b5b26564ef6dec9f11ac6340969a70bd5, 0x385a3576d1271a5c479a3c03345d537d4be905415ba8a1412a40553ce2f6ab25081894387094c8216c96fb2a), (38134, 0x9796a502db15be22e26ad9eda9a5adf182c16a053d231321149fe8e55ac218b5d9acaeed640dc300b1c521d, 0x2abbf15c93746d93379c7bb46b9b4a2e76a44f50b8e27357d3a9f0d8ee72fcbc6f5a22b4939d9a21ef6c0eb9), (13701, 0x49db2aa267afe7ce0378838a7ecd0a5e5f66d0b5b96ba451d1da439326ce99b5fcf73876f84b731a181eeb9f, 0xe46141938fead0bb2b4ed36f24a0afa4e26857736e1b84d132dc5585344b1ef535b38c5fbe5880c190527c0), (3646, 0x18390e31bb022724584a03ad803dc5932ab33cdb685466d56cd3cc4d53387164b2af25b9884379769d8fb99a, 0x24a9354c3dec227d999a31e98c394a2aaf5ad28ab499580d7e0f10ba5683076bed712d84114a1b8caad87e58), (49083, 0x1cb1c1dc0cb5e0ee79b964170dc494f3e0d86c4f8b9c48d0cc202da48f80ec5aaeffabe9aed635b41df28cd6, 0x212faa0c26046c9e688fc6142f6157947ab5cb843373f06368a15934e87465984b11aad238c73fd65f7baa91), (10463, 0x2d1a4754a392f60d82300f1289562cfbdb73fba2b5d742e43d9dca98d9ab9359bf3bad113da1b72995e602e4, 0x45cd25a426d5e2f629a9d5e06e55c0cf24fbb71d2fa9a787f1c2b41df6c4a0afdc96e6e6ddaedfddc82d9dc7), (44831, 0x1f69aa5e597ebf51bf7071b0a5d6840d5d818f7bb47aac35de8f3860f589c15b85c4d5d9478849ee2c7e2606, 0xe1cdaa1d5bda62f5b6c63d8a32498218cc3a734f03e310e404ca400016d95c903b4b65143142fe9b644f29c), (54016, 0x41aaa8c9b0ee1112eab2052d40f3f546db6989661234c54c3b5d998759b740cf857688c64895fa215fa884f3, 0x10c5ded17235e578b70c9ec0f36027fa4eecfaa56de460b4ce108a5027558205d30506db911cafd60558e0a1), (1909, 0x278a7f080189d67f2ba17f2197f5fe8e339fd586e71ea025000912610f5d6f2a65708a1edd8254076a44c83, 0x2dec7cb3ce6c0f3a4e587f2fb4b1c7f99bbc26ca0b527e7b42c20d8dc7f768c5ae08c6f9960c63200ee339f9), (51322, 0x3a0fa81273ee64deff05eb11b639aa6c3b255723d34668d3ec26e203ba7d84657aa79796b1b7ab450af4442e, 0x1840a179179f597a0a090b8aa0025d84323f2ad09ed9cf70fe9dd50e4e826c6c431973ade0f7612296132aa2), (40060, 1, 0)], v100, v101, [(892, v100, v101)], true, 0x4149c02f20fba133eb57b64034111bfa35ce0af6326680119ba9baee9a2a7df078d8a127e7f4797a3e327873⟩] rfl (aoP pr_250) rfl
lemma pr_252 : Pr v102 :=
  prime_of_comb (F1 := 0x35efdf93227e7c08738111) (F2 := 0xbf4ada9629b380fd05126fa) (M := 0x284dbd334efddf6537ad06043968a04ddbbca0c55909a) (r0 := 0x64086f98292501976ffaa829d5db52433882a889e117) (fuel := 45) (d := 13) (invD := 0x1d7feb5c121501aa05761bcd727eb0bd7e6969aee5a8a739fafd03621167a71a0976d9d53afe84ae6cf10bd6d)
    rfl (ltB rfl) (ltB rfl)
    (fun _ hx1 hx2 => bezout_lcm_dvd (g := 1) (a1 := 0x35efdf93227e7c08738111) (a2 := 0xbf4ada9629b380fd05126fa) (u := 0xed645f791b9e537b0d17db) (v := 0x42ef7129d3a7b1545c03e) rfl rfl rfl (Or.inr rfl) hx1 hx2)
    (ltB rfl) rfl
    [(3, 1, 2, 0x2b635c551447a7cf1bfd78090eeb4d13a5a2fc197fb133a8339c34737bf111aa848077e11114d70105451994c), (5, 2, 2, 0x2270acaeb0ddb288eaae56b404ae085cd9b49cc96a28c99956a1944d152ef5e0709e610d5e2b2a7c0b524d082), (7, 2, 3, 0x2047ef581fc388e62a026b152cc62410ca87193f07f5f0521f710f27a5eb94b48cf6838e129718ea8d16304a6), (29, 1, 2, 0x95341a52dbba1093e33fb3131fad3a8c082ef2c68a13c0e5492a7680d28b21130384cea8be54f9eaecd7b1ee), (43, 1, 2, 0xb956423f1d00cf014effdf77bf3f37d63816878754dc46d7a003389c403d45da501130e6cb41ed934cc6616e), (79, 1, 2, 0xfde69363ca2a99a31441cad0d0a463c9d83f1c569e058840ed48c72ec7a44a966a9a4181a8930ef8c5a17546), (709, 1, 2, 0x3fac71436b34d75fbe6f918f8042af27146a6cc27152e862abc18b35720e9bd459cb77c558b97cc0c1817b53), (0xe70a8f998d77, 1, 2, 0x282f054f8741d9acf073de0d7dbf642ed7807883b67bd6cef24b0d371c5839b6befa8be46e4836f2fd0a88421)] rfl rfl (acP pr_1 (acP pr_2 (acP pr_3 (acP pr_9 (acP pr_13 (acP pr_20 (acP pr_45 (aoP pr_192)))))))) rfl
    [⟨2, 1, v103, v104, [(2, 0x2ef0b037295ac58d35743152293d7e216d14606bd53d1e6ae5e0c08b3ae89010630595e649e8f445f0db80927, 0x19311c58e8ba1af2d38b746a5d4c7e021fda80d804ba017f8c2c830291486cf20f95488a6ae0da13be8b8c2ae), (65277, 0x1d3682309358477b2fd69fc1cb154ab20b1ccce98daac8e88bf3adc73396a302eeadccaf11e01cef3ebd76a8c, 0x71b4c11a0d1682ea74abcc213864e8f95cd43c8ed543a288cfe08075f1aba39fb75b09365893e4220a6dd0aa), (59225, 0x4d12f85963305729b7199b865fad7a1b0e950acc64d4588d6d90242877b0d41d90316753ee6625d51d0474ef, 0x200d51d9a8db36e1d3a7dbfc2cce3f634936d9355668d3632d5a0f66f41acc024302d96751f665d1f1fcdbd88), (54818, 0x2994773559faa51b78af3eec4ec30e9d42f7f416bbac642107c71a23edd56d4f8f2ba497f1dff4158c1e99563, 0xedc436d72823b9d710e42d83d7a5cb9a5bc1b62d82cb4a9b0ccd83710d1067fea4c06d2818a2af20c26549ec), (11076, 0x2f148198f0dee3d4db9562bc98dec754d8f1fcb5d7b654169547ddc99b874e775bb817d283b8d774059003941, 0x19d43df27591427d46d5add7a58434764bce9203d57bd879122cd6a33627bcdf0737e26c07153d5a85ce85925), (36350, 0x210af741ecb8978e79cde942f184ae9756dd2f86b05094300b9eac282504c9bfd92406d925cd823119ee84712, 0x247e6f97410ed164344f5dc4f9f4ce704ce35c6caf4ec38c1230603526606b38a59af6ba6e136b3d2d24b58fc), (53981, 0x6b7b83727bfa80989e71a99871d391ff4b5c778a24e782174a8ef512242e064101e3d7931853b2d5d0957ec3, 0x17258776585d40ce28c3ea2bb494211a57efb7b5bc54a7484c59c05cfd33f2bd7c5d0a79f04a46f1c8058703d), (41181, 0x146cf1259392c4ba5a0513911edba25361350577e7220bb98fd3010e30e2b491b2f22cebe6741974a266bdba7, 0x1a84147f5f474b0ca2bf4e7c1e9c8951faf7aa345acbbca64d62c8e61c6ba6cdc66de94d1c729b30d3ea1731f), (62270, 0x2d7f5252749f04b64813277b2b73946f8b3dd6d45a00cfc8a94254f2de40a37b677ec199f086f7fb41b956880, 0x2b3ccf8ffc2542645297562c0f9d6761c2f8c3d6038c73ba3347ab8f1a807fa3c73032c07f8a9b6fccb8a39e5), (54964, 0xd87579e2743a651b94059077dcb00b4fae04e3f848ca1c10fa0562cb4a947dc07a2b9376f488ecc38ee6b6a3, 0xa069a028a64988eb3d842d14dd88e0230e848847275a29db08567e886396fadabb9f8694da645884386617c6), (48067, 0x5c0dfc58972abd1fcb8e311f2e56d731f7a748fe6661322ee8e3e8c75991c1fe1a64150b24a81b6ff96efdb3, 0x12f10a0009f48938787d7efbb04df2f9dcc50c32d2a462a2c70dd606118cf0067dff77739c1acc118c6a54c56), (21280, 0x2fba735977f2bd051388e8d36ea653187bed28953996680c6e25516ef0c317121c06c567c868342ffe58432f7, 0x1580d23ec10e35450d88afa0535b09726f1575ceeab02c712a17b5b363cd2c1140a64dec85a55c08ea07763e), (64483, 0x1f2aaf5210f05ea23ad8bc67091f0e55a4e3925ca8b95a1885a976bef616f15a6e12cbeeeb44cf121ba353fde, 0x25e6ee1a881eef11db677b6e9843d8f867d8d7089cf568baad32b4d1536efc99cb36179b789f0d2b693f1e1da), (32178, 0xe2f737415695c27cc8198251a63593b6f689ec8e8232d1c396fd4734c6387f23994ce138d665f35fe9b364ad, 0x279c99a99ba6ffd5de1303fb0e0447a29df37e58e32543b603fdf5af6dbcb39e6623f7dc45c1413f5a803417b), (22517, 0x2cc893584d3acee89806f0d25e95c0b163a1d68cb1cf4c991b7a9d65257c2f32d3b80b40550916a6b43a46efd, 0x15a4567bd3bd4f7cc371a1edc9e23b4c1458c359156a5cf5d09a9e30bfb83c891f39b477b57a64221ba526c98), (50310, 0x28ee65f3412241ecf5051863e5dcc22fe8decf4bf5a4234a178216455dd1d6da70fac1fbc115950a3741cc4f1, 0x1b33a017c59910164c927c181e347a4b08332f60749fdfa5ee348200a9e4e94d9f2fc37fef3e99768af233aa3), (63652, 0x234b8f1900cbd82707a78ccd73595eacdb86052f1af9ee3a06c0941d10c17a2032d3f53ff1270b902b2829b0c, 0x170465b32234368aef4a54a529dec055f7cf7824bd5a42c5aafff5acffe6c3649a45ad5673aebcc426977bc9e), (62994, 0x18765439286a2743f1278482bc51e453903ad6716745453768df329d507aafa88aa6e3945905bd9d5554bda8e, 0x1a2c4ebe19c341e36ce657c9673b591e39b656560b3eb7e865760f5065436cc6783912d50b812e926e761e5e6), (8103, 0xeb3c73982e851540aa150042aca70a3dc32efa90a8826fdab573959ce849a16cbe6451c6971ba6746e6effa1, 0x9fed15cf8b42459a0526ce778b219aa586c8d92fad74ad7ae12dbf4995d640a5bedcc507504d17df5ba310b7), (64985, 0x146dfa22f4140719359675332667731fddde7d4d0ee78b34e3920ae958dd75c38220e9e1378a081263e920001, 0xb1d32f74f98aaa920790501e43fbd11385a207598483f70a227d82dcbf7f37b7eb97ca9ced95233002eb79a5), (31159, 0x22ffd814ff9f3f377516190483573f02236a81101fd1505b657435c8091c2ba86f1f50cbfc2db115ee90f44fd, 0x6b1c87322e4a5801b8dbdd0f428f92d94fb4b96c5eaefd042ebbaa40e35c4b16b96de14969694f8858a924a6), (4219, 0xb351bc7e382bea48aaab888f171ba9d741e99e64f1c85063ade6eb7c104368cc3ba98afa361233a0454ded98, 0x2b91d12faacc1c064be88aa3b30fe2af8f443a5d8b4b57e9d2b8101953e7028b39450ea36dc176e5933ff9592), (13266, 1, 0)], v105, 0, [(1, v103, v104), (32638, 0x2e2c549b769b96ee337a4b93a3cb4508db29ea6009d7dcf51674856ef8e48fb2f47ed9c350aacd9452b83851a, 0x1547927db12bc1b943b4a1b0722106baa3f6fa7d7bf0a293b75d88f93f0711037c7dae3b140287abd8ce0450b), (62380, 0x10842c4a5a7dccd6ce1e5525d8081865d333a95f1173dd50c1cad8ff782c063a4762523d274d4db07f2168fe0, 0x167c5a74f8e84dc40000bd7a5f7c3f79ddd2373b20209cf83e08097d5fd961a9684accdaed94855b667f3c114), (60177, 0xaaf3edf99d81e68cd0bd126829b075e3246b31b3881f45d29cd83d8cee8078f2ca90d0f98fd2cac6483fdbd, 0x25e4ed4354cb4deaa5e4a207545d403105367b81ecab925560ead512e92a26b3b69cef66013d25bf2db5f6781), (5538, 0x2317f60ebaccf2a5eb7987be2895084fa1211420d9e36fc0e0456bb5d05946bb1b3dbd720e5e716c49a60a90, 0x1d3872a13e2daa6c8f195a0bf8812600ed947e0c4620175a83a3b80912fcd85793bc16281a65013a89ecf5a85), (18175, 0x50e4dc7eee6999d02ac0a0177f361bd0569461b6dc9acf9a5fbf7e3166dbc5ed78205bb61cd2574c5cea7e0d, 0x12e1480b35443cfe843062262a8b2c2d1ccf94d9dc5cce73b1e20bb2f9a17605fcb4a3cff729aae4097f96b1), (26990, 0x2904a5a66326dcefaf156872a582a42b739107446ff2bba8c8f3e32bd25ec6b9bb798f52e639b3177e65360ea, 0x2df8a55e9802a9db63a6519e48526a0a1fa1bffb5e1c9d7a33255224ce040a3e8449e35fc1edfc541f89fed48), (53358, 0x1c172a3b2df1e8e33f42c02a60c606162d6b3dfc49b33fdf91ef1a4349b94321001781e91bcb569865b7f7c8d, 0xf82536e0fc39e2ca82c220ae3d16ad20ce7fd2450716bc7f4ad1e300a3f04fe801be167004f52ee4098b3f2d), (63903, 0x104eb9a538bc524bd2565f665436b5ee82027ffdc197aec8b397aeebf34668c4fa3fec69c5a94c8e4d5bf804a, 0x2b5ce775adb6fb95f2a9e90ce3f456e4fb7eccd5bd42eb4af9746bc88ef577cb4534c29c221f8c81a0065bb79), (27482, 0x2bd29ad2fd0eea4f0c13e2f999ecd75228040f1796b0a1d830222c314e4201e27b9882f81965e6047d6c3b2a8, 0x2ded54e52fb9183ea62951064275a873def7f5d891c3e3e9e6afcec46e7574344e14056b66670a5e31d123ecb), (24033, 0x66ff7a52bf618df0950bbebaac8c738d7750d30dd382e277313a37a475fb8dcd8214dc8ab4833fe4c7a233a3, 0xd521944de3fc85322d3167761ef0a06cf9d665cbb8fe1e4ff64612d7d5bd434f4396026c7bb7d8fa28bd342f), (43408, 0x2f82ece6e2c3bfb62e53cc58d9ca5c5999df26c7d5f69f049bb4ace511f37818a8d4ca66756ab5c59b63078f, 0x26d855b440b8252d6a0f9a1d482a0a21edf34eddc79a8be21a5fa441973e931b35ef9a6493f8ab257202a9e5e), (32241, 0xb5d0c19f886a5f2dcad13dcf950332ccc189f78feca1029f184c63202a727346ee377022487ec4333173fe2f, 0x29d5b4d5d5649aed8730ed3a94ad2c2d6b146fbf9646e0326742ce3bfe0a7cc8b39fdb017848bf42f78a12af5), (48857, 0xcbddcd65c0758dea6d5e51c9d8bc4ae7816a54d1a9480fccd874aa629193486bb8358ba096cf0b35ae13ab66, 0x13cb9dc3b65864e44381408c27a633ef72f3a61f4b83aa179758f3010f6ce494b791a4d56272123e8299a34ef), (11258, 0x1b409659d65f76d131e8ba8f0610943359565cc068ce5d8ccbef1073323ead3da3528676f1e1e4c71d5cd8012, 0x217b14a4c59770b625dca4056a4eaea59eb26b961d8f9ff2853921e90381f2115305b5c26c38856caf92f0e99), (57923, 0x1779557d5a4c4dc71da6f8ba38bdb5ab1ee237f6f034bf420c99fcaac6dc4be614ff20761ab3763b94a34ae30, 0x11f68ea48746adda2bb28af33d9fb5b6b356ac6a7838e822f5b91d8e9478e86ce1fad30ea15c9b527ffe7e438), (31826, 0x191bccac023daba91f96af828cb8b6f97e1e70f01468ec95fff4683f2a8d96c1d977d0a2e9e32ba7c2a0bc486, 0x5ea8121458f4450787e57c0d0196641a8abeda329b5a974a44bd659ed133718f1368102e83c403a84085bed), (31497, 0x950c9227a858be43d40160a491779615e7b57b65684efea2d9cd6e5b16020c33f57a4146f452fc4c329a4b49, 0xfc362313abb396ecd1cd2bf3a07e29a22965ed44e8533fe68d664424b3ecbfd833a66522a2df83782b570d91), (4051, 0x217f14a673bd75ab10518204dbc00ef0a5e9b4ec5b55c8383c1b73c7cd66494c4d27cb24d19b6a1b0e9894f67, 0x8329d84fb5a0945c7b6bd4156172cdf1072f5ddb128ada46112470a5df586826072b95c8c492eea83796df9c), (65260, 0x2b5aed13692e096992ad7103d620c3637605be0ba5f9eb851d292484c32e502926ff2c4ec997be62664e5e055, 0x44593e2f72f5cfcbc2a657ef3daea5eaaa8c9dd060973cab9788770993d5cfb0a2fe2d862d4720b6439f1682), (48347, 0x9a3cd6a0ec1122865cdd1e046448dab4d564c3dbd551939fe122d1ec288eaa8ca35ed2c83131269536a2907e, 0x28889ce1cd5201a73fc61180c8b7060976d78ea8d75fda79644278c7e791050fb8dc67d30d1498f16e9eb335e), (34877, 0x18dd6c267e1a4f80bf2ef09fa01be37f4a8b21bd58eb7b73bc4233b00198a4c08f7db1a2a8d61182dd366d0e1, 0xe8056db2ec35ce6a8e563b1ea039ec250f936dc165e8d499bd3536bb8a4e5fdc9328e66df84e17bd654c1), (39401, v105, 0)], false, 0x17f7ef3aceb1115a246ff696ed06ef99f6b5a5de1a9907df1bed92bfae2437c527b090fd3feecbcdb883d99e8⟩, ⟨107, 1, v106, v107, [(2, v108, v109), (65277, v110, v111), (59225, v112, v113), (54818, v114, v115), (11076, v116, v117), (36350, v118, v119), (53981, v120, v121), (41181, v122, v123), (62270, v124, v125), (54964, v126, v127), (48067, v128, v129), (21280, v130, v131), (64483, v132, v133), (32178, v134, v135), (22517, v136, v137), (50310, v138, v139), (63652, v140, v141), (62994, v142, v143), (8103, v144, v145), (64985, v146, v147), (31159, v148, v149), (4219, v150, v151), (13266, 1, 0)], v152, v153, [(1835, 0x2a017c0ccb095e97be85b6ef42f969fb9996d65a14b09238ec74efba06e294ff4e00ec6ba7d4aecbc38aac5ee, 0x7625b7d36c67ba40e5ff7b3bc70bb32d9ab6f5527c06340c80b733dee092e5b662f62d8c8738bfe583d31f09), (3003, 0x1b9f6112c39b781dfa4376f53374c3955ba959717abeb6c401559a1e837b6343759c550a346725370c4f4d430, 0x251e4ca5c2e2d1cced14b67f5eaf602c2e653a7fe9872007f3c1f3aaf0f1f41233ebc3902dcd70a4de71ec8d), (29911, 0x298cddb71904314e3e0f975aa6b98e9d519afd85dc29509bdd7c63b9f43b16fa554bb07074ee1c95cd8fd1da5, 0xed49fb55061625d0c2246f0cb5bb49aac179b0bd673e2e47a184fb9c39c59d85cb63b93e745e8a9a9d7d8522), (42365, 0x154036a8d97e7d09d0828ad1664cce30c30ea1e642f64de5fed888c4eb6f818716d89371c1f90beb22ec540a9, 0x165c1dd25771058ca819a2d9121685574137622bcff78dc964b05e5fffcd11091c4025e97724b2c5711f700a6), (3402, 0x469e3b0116edd1ff904c801e78bb6fa64d5de5826e9913404b809587d20394d3549bbd5a6de063db39fdd351, 0xd5350b1883c606aafba1084fefcbe5f45c8211d8233f2bd1a03573493c53e090818e7b2b839ea3bc2f00880e), (10304, 0x2406b36639b6c8618f5287b876f8f5c14ec492e785f1f8b5990d714ae3c62030665cd5633116ecb8882da9915, 0x298bfdbbd30862ede42000c2cc590089ef6ee5449e14636a84b59bef15ee8f4057fb465530df2b26865e6c863), (18146, 0x2134c7394655c832047f7e2a8ed91125625b7b20ad65005b5f1d73c625a24167d08f61cd54667c51fcd3528ca, 0x757a0ffe3a85a7343408281e65847d669d98e6d81af52bd083044ca2f80dfa00e79b8b09e97bd26dede005c6), (63668, 0x1c24236114f13f9ff95c825b6d812ff40bff88b20c81adda4b53cb4407560b420633db560cbfda66ace06eed0, 0x270f4ada9396a1682103a23fef6e77b9398fd282c6f1acf29bebd0b8d6836aee1c20bf7b1f5e74611af13bdad), (1738, 0x16ba94ef89f0bdf75e8902af8c97b82c00e8203c32990890bdc531153b35b149583fd9fdc18a53d0e5dff0232, 0x240ba109a3df0455dad130ca7582635be5645b646b5f34fa9c27b3b72d5c1faf44bdf945ce990caf525bd857c), (43323, 0x22df6952d46bf7bde5e6cc3cf61409d1683c657082ceea2c76f606944b8bf6dc143462e2fcf11732f28db3762, 0x70812d28497ab0c36fed84ada46b848f55d6976335e31210ab4a0a26df45e316758a72c3bfb3e0222972c1be), (16123, 0x7e4a6d9c2719c79df836c5f904a920a50df55c31f8b648c6d173be1561cb75fc96476496107504efb90c5d67, 0xd7840a634b05acb05adb525328613bbd99ffc77a633605396ebd4ac0c62a72355e64054f5afd0ca854e89733), (34289, 0x227858c95ff3b90baa251990885cf489572db295c58860b251d6a1a5f04e528b7021ddd237fbd14b2d012271c, 0x17252bbf2ad236422160acdd9f7e9118e14d7830abbda59876d66f64f23768b9d33dbb7abfa7f5eeab188da04), (24800, 0x14f38e9802eff60be10295362ca33f33f1f3d814923a818d120df823deaede00a6783fac1dd68ce2c551b6df0, 0x16c8114b08876fa2a5997f0feed6edacf4071e476761530546e36ac2cc4c80f932babd798978eec6a440f95e7), (11235, 0x20107499bcaac35eac68af828af5e309a9989b2dfc123db59555ff21dd03d09766d6e3112cd2a76e3af2c77a4, 0x1c520fd4bdf5e5526333339a54b64c0430c19721309df4700c51f829e77ec90c4c518e5165ac7d25a7b2adb70), (12719, 0x124d80dc76bac29a5bdf7fd904ecb308e32e93bb811f07a80b7bfa727e27d2df3078363a080baa53fded0b7d7, 0x22f6fbdc5e737ff5310e045bc47af0d14a827b7e6e757758cb34622e1a0f8d5fb4c20a8030ab2c3d6e996fa9a), (60006, 0x2b91ec37f51d64247539be32a8bb1b551bc57b119578d7ef5ca421ba64fb3a19c1ebfea14bf9b5275234e1ace, 0x2fe43a8bf998c05917bb328de312e2e4690712dff7e5f0a86dfdacbb3df76643b5e451f2f38ebc8ade0f1157f), (1813, 0x304e061eca6c7072713a95b4d0824fa0a56a9558a25e90b4a6e05eeeac1c11a598f4177210c21a29d547ec94, 0x42c86c50b4a4c9a969cc3c095420caaab99326808f3e7296aadd08a03646d1604e028f2b6049bf00602c7997), (46012, 0x1c1983425abe9f1a90487ef12e3707d5463b15022f728461214389180fc3dbe6e1a4c42f1eadcffbb0dc4191e, 0x28bb7442352ba976f22cedd1be046e8e463368f14b103d4af38b0f9dc152ee7b1f957c0e539b91c05a494a05a), (12244, 0x2b6f3e630cffbb8a37cef67d0d2db899021628e4c17ff6824ce409c62160b65ec83a3f376cfb0a7726c04a2fe, 0x9756ea6efa70258735a614e99e3b3270c6872f526c6f9db7514abd13177fbb495bf9bb7b9d2efbbf333a2e65), (37652, 0x17f3522640cc56f685f5d609e5733cd8ce0e11f1c0e926deffded855a00ad0b70e1f37c923223a6d085a62ec6, 0x2cdd1f42c6a719531b350845dc5e53dab30ab17f70ce0792c3dc2d067e7fdfcf728496dc1e8abf16e778782d2), (55775, 0x1543e39b1f3075e29ca512e39f0c6cc0f12fbae53b1edb0bd0623b964c8f3fa05b118f684c7c28bcb2fadb6bc, 0x1033f4068dee62bba1636051b346732963337414e5360c4d214e4741fd57747ee124ab8364a5086d5e06e73e7), (42998, v152, v153)], true, 0x19be12abed1dd81273d27a7a24b0ec57058e612fa1134c3ee69cedc931008f1b16675ad64c1780f22bd361aa9⟩, ⟨3866333, 1, v106, v107, [(2, v108, v109), (65277, v110, v111), (59225, v112, v113), (54818, v114, v115), (11076, v116, v117), (36350, v118, v119), (53981, v120, v121), (41181, v122, v123), (62270, v124, v125), (54964, v126, v127), (48067, v128, v129), (21280, v130, v131), (64483, v132, v133), (32178, v134, v135), (22517, v136, v137), (50310, v138, v139), (63652, v140, v141), (62994, v142, v143), (8103, v144, v145), (64985, v146, v147), (31159, v148, v149), (4219, v150, v151), (13266, 1, 0)], v154, v155, [(3328, 0x12ee7171877ce25b99f4597007cbef26d702d862b1fd2601fdc49e8fb7c87c310c7f292c9c9f65c73e13ed81e, 0x24031d3d8f65b2049c111798919bb00e54eb80b8142241b21b23892cf835272b44289ff8003698ca6359e345d), (14086, 0x2689104c599f49b28994139a27fb52f87abe40c6ba64929dd2d42ae2e46bede8523a058f456624f3ccc946f03, 0x1435e6ce39371c9321b74230bfbb8a11fc32aaca9215919a75be85daf1fb1a3d2eb77134737c077fea894617d), (60411, 0x1900d409ed6f50abf28208c2c13aace3bff9e53d3765c51e11f20de7d3bd6e2d3046e40fd2ca38a751f667106, 0x2a20b158af2e96c2b34f72b0df5a1bf201c57364f3069be81436275d2d0010b766d0b0c3c7ecb7508f69b0a58), (43781, 0x4699064f5e3c0d0dcb81ee3c71660e67ec59af37f0934d32f853ce0570eca0c54746cbd39576957b612542db, 0x2c14398812f9cbf8b5d814346365824b83ecdd1b1e31883d07829eed1e7219fd2bedecfafc4cccacb4d8fe103), (54383, 0x2c8a6143d92fc68937761decdb5dbc22b8983ef84e68f747ef7ed619b87e806d879bcc568b42fe1f2e1caa8d4, 0x28cbda6711d527be51772a8a90b7a3351d0c5706aadad9a610a9a443e690c028b35e8c2f7df3d38c213d55f9e), (11442, 0x27c862a2edc7e0568d6626c3d513082003282a114d325c2b155ea2146b50a6b8aeeaadfdf1bce13521e4d6337, 0x24484dee9d6e506ab20e13d81aaf7cff8c434e2074771d42e4453345632bda297f2c42f97e7b82fcfee22d08a), (61580, 0x556cfd128c50c3f7a257b6617463468e289db506e1001222873b7f3edba4a324c6303d81c70690f3574db62c, 0xc0a4338b5aa9d545db7a458b7466e880539d07959cf1a9d6c7a8c6dc83599eba6c5bcd484f551fd15834ac16), (1537, 0x199fcf0efb6128e5ebea8b0378422afe67fc017a4bdedd9bf1f1eb4f4bb7ced04a969c13635a244699420184a, 0x1e772ac3aa347a451d309591c49307f931ca811ad2fe1470a868000a962ee6caa8f2baefc318da00dc0556a45), (51836, 0x620c8b21c1877637c2197d37ea06748168d2315efb6507e68cd6759c9f9becf0ed9b1b5d72ee32aa2d92e18d, 0x96e4f8b68496dca647c1c5b020449bc7a7b75950e96b4e4c0e032b9c727a8d13a9378700355cf2f94c492ea4), (46546, 0x14c8a59a232a1f9ac79c21cbdb0356fcb1fb3b635766ffc16e1e9183da87831c138056151b3a94c44c9c67ff9, 0xac27024454ef3481cc5559844d34babb35c0f7c97c9dc265edec91d14eeb7a2b175e47b074029b7417d1eae3), (35551, 0x1c6e5490ad62fae787dcdc5aa49a6b5e710872e9a1f59292f7977b3da58b7c026cbd86849a4d7fd0a78d07994, 0x11400a3a4976010c1c39bc8d22ea880216bc7d0da4ca402b19579418ccaf886c48a5e8b79b617556f64a51482), (17597, 0x23417173378ded69ab66c3fcf40feaff4b020365e2a1fdcdd1c28690f8525c0e4fd82cc558a1d4b20e1ea84d7, 0xf79e0b5830c3b8d00821262407f15492748364a6ee3d0c741117cbdc72405acf4394aaed2b7c48a1c9483716), (35133, 0x20b84088468bfc5f25716b9eb307a54d7f2018d61818a74092ac8a09f57d53ab6a653c2c711a9584fc88fc4b8, 0x1977529706586873832e254864d3e831073a5fa0d0373ea784aa5e7626d7719661999515cb90f6d4b510e7bc6), (24822, 0x209a60af1b52dc0c4f0463cc9ad54c3af8d3b7cd782e2d27742fad57e7f37be1efbfc0b2dd4939fdc186b760b, 0x2eb4f836ef4bcfab378ba8cde448428315088dbee74b5b2da785125faf9211ce251b1b18d6e608b473ad9a2f1), (9981, 0x142eeefbd24366e9203a253307fe7058a346f216f1d2b15d5c54ea044e4210c76b86a9d2d1e30bc74da70fe77, 0x1469f663cd60a457fb0039b39b3e32c2da61c2ab316411147e45619abf38b490456f93c035433caa3359ec0da), (6987, 0x1402ee376a000460346f79151e4d42fcf471c6301eb2512d8dc050e5eb874ab5391c1c527d18f79e05069c616, 0x2f1989b8241b3833b0d4d02a51bd907a82d39928cd3b99b99fd01a8fa0661df97314393cfb35c4820d1f1431), (19979, 0x17769a2db3abea40cd4a530a3210ef1534dc0db48e3844a1db10c4aeeb181dc0d011bafa37981611818bb722a, 0x1d12db8d2d38c47e29f72f0e297996cb23f4862ac69cd2d9c65a1402886efae7dcb500c6b0dbf975a6cbff29a), (38698, 0x16e33ebb1cbbd43a865e35c94bd1b3dfb0e222ce076b9a4dec8e5916a972d6a95ef9aebb76decb0329512cd52, 0x226d3c0da0dd559df0a977b3af7dc2c964f6f339e8e443f45b31362aa645e8261379fd07af8b22400b717a21b), (43126, 0x1d56738aac3357215757975f9c2794dd83630583a2d10b8a7129029749f8fcd709eb5573332e7e7a18054db6d, 0xf8b8a470f310faaf7489c7b4bdba2cb53cec5772210b331761346a5eac638e666dcf67fb78cd536f08f79af4), (41066, 0x2674bc6c84cf99c204516ff3d101ee9f45d82b9190dcbc9bf506af221ebb245d615e1f73db2de2aa2bb1912a3, 0x113ce94622aead4c72b5ec6d1e1bf9712de41b4774f9cf5d8f678edd7cd3eebc70cf1e94c0142595d5da29cda), (37114, v154, v155)], true, 0x1cc141cc676e6c5dba80ffa441f830bcc6b18aa803a0177150e2678399baec5241923bde6190cc15d416ebbcb⟩, ⟨7275479, 1, v106, v107, [(2, v108, v109), (65277, v110, v111), (59225, v112, v113), (54818, v114, v115), (11076, v116, v117), (36350, v118, v119), (53981, v120, v121), (41181, v122, v123), (62270, v124, v125), (54964, v126, v127), (48067, v128, v129), (21280, v130, v131), (64483, v132, v133), (32178, v134, v135), (22517, v136, v137), (50310, v138, v139), (63652, v140, v141), (62994, v142, v143), (8103, v144, v145), (64985, v146, v147), (31159, v148, v149), (4219, v150, v151), (13266, 1, 0)], v156, v157, [(1768, 0x282bbdf3e0f58b1bf80c057d8e9be6cb812773624be18dbe0e41978aaf60f2b4a945b44a932e92c504aa61b, 0x46b5745607bbbaca11b80c7fe908fdfbe3fd94ffe306abd8bdbc8d6ee6123eea10e274637e262ecbeb5d1d12), (44502, 0x1738026e2092d77e0d3eee61b246bcabcfa7e718c17a53d87d66dca56431dfdaf85fd6228ecf652d74d128a9f, 0x11fb27992f190471dc1503be0ddde61d95b4afb44fe7ddda8a0ddc21e69323ca02768b60eba1078f9836cdccd), (16726, 0x2ed6c8530a27e87b7f8b2721102a72d74029709d99d2e08dc20783548757f92e3f275db91ecc3539a6b4647e5, 0xf80b35efdd1d1feaba7787856d9a72a0d47e22a2f9b5528063d5a5e9544faa85acf55a34cc7bbf6c7cf6e4d1), (20832, 0xe12d078234a88355b2ec753596a3a70c0b66923a854722ecb5b46ec6982f2dc5930a9e1ef41954759f06f77f, 0x227311c1a21b5a2fc9e07e8d7bae8c00a6d22f13e826cb36c3bfd9e49860353ebc83ea7df82b9b83980a447b4), (29568, 0x1261fe3cbc98e7225fe3bed7c6ac0d03b9fc32dafe9697e8499f9ed78eb98466762a1fc03593b1bc6ff614c33, 0xcdcd5822485778919a92208028fd5ed71ee8eafc44aae814bc26b27d1894b1b5a5a7037a623f2fe2c5153425), (20851, 0x28bdb1f5fa345e3ed37bd0ffb7d3a050eeb6e89bf7c9c29ba3eff299ed51cd2bb20fd7b738f11f810ca9033b7, 0x127530bc0c86fbe770cda95f3c4de1c314b392930b1305ce204d085d0c46f08a433a951b1d98f4f91b7086697), (42430, 0x1ff8b91511958f05d59f44800d4880a575b310f0c4bd5ba7af7d18895508b65ec479de983d8ecec793095c73, 0x24c9d0fd003f9664f4de08ad87245c7f508be5bdce7e509b21e10f9b57fd479ec21e9c94e43bc1fb6fdf63d6c), (62886, 0x18c8e988c275ec28aa9fc0220b45c5ea58283fed1dd0fff0ea11b44b73bb37b45a4637b25c1382a2becc24545, 0x26371844a117c9ba77066beb8560aa2d53c23495f282e985d6ed66d5dd6d604b0c6ca2d82e54e8dd403dc343f), (2117, 0x20d2998642686d694060706525e387a2db3e158794c8a3e1519d9281b01b1b0b9d1facd0bc86803c47333e83d, 0xd5e3d0a4ae42794d2a80b3fd54ca2e00db106ac81f925fe41f8bd08bf1d47a6f3df43984e6eb5377bbabc947), (37769, 0x71e9771ce5dfd1abf85600aef3ed0f5a1ac3918d4f421a7a3288bdd498eee430c7a39958ca2b8d40b843a2e8, 0x2f813ef985bfd4c42fbc47ffef66d433f776c8cf4bab2341f649dde1a52e3261aeedd996ee209b82d5c1ce19a), (29996, 0x1c869fcb7b8074c138d849afc659124a2808f348d1212b9103a01bed9112b772facadda38523bb2501fdf9265, 0xc33ec5c0b62bf62acce7319db2c6bf320999632bb8b425bf8bdda5270ac3f3539f1ada65c3ef5dba95bb8490), (35456, 0x311baf6c7a4e7f9a4b1a2eca4933a6222949645da7f3048bfc87a032669ff32ccdda62f069f7b70520f40a3f, 0xf9fccc55e79986f44896e5495edbc72c8ddd7347cddfb930dcf4dce6e40a73920e5d6ae7b5cdcbe1de5b77a7), (54117, 0x170d7cc852cad940766e49d10e98192c95f571e32b001234e08e7d1de9ff1ca557ac29d83fadf52d287c3e7fb, 0x23ae4925327cca80ec60c9649a647219f2806ecadaad3389b24dc9aaa59cac7464565af97cb753d4d91fe126e), (35196, 0x882446717013ac5d20c58b574404c09a36c4aa7c7f612d6a31fab26d5467b368f084810d9aa7f9bee34447ab, 0x13a66ad187d7ae6b2d47578765773dec6ef181c3bb159270622630c38482ad749e7294b940ed0a6e6745b967f), (46547, 0x1f83d7a23d8e412976969ecb37a64132eed1a0d157d2807cc62c32b81ca27db1340c8b5de73530b52725b548b, 0xa6fa3d43420158d8610cb6ba6aaf54e37e306d241ae95f7c95920408e6cccefb4b7cdc8ea1fb2ab61b24efd0), (25853, 0xe0d71852f3c722d7615c94194e3481f0607c97bb63bd8fa3677584249a1375efc636aae96935943bd2be0d89, 0x2a0ef2defa329899ff6c4bb89be4fe12f22f823ceaa99f5e62fc63811d4efe2d9db4f61bc0cf6323886a6111b), (33756, 0x129f71d5b5b0e947492fc07f27c37c44031f2dfea4c457d2eb138a0548a26a5868913ba4ba0f6338fbbb8bce4, 0x218abb699c5208a9eea988da6fc704344f86274a85ad269456d0eae96e119062c7c912b5e031c875a7b506a2e), (33533, 0x273877863d526decfbba3015bda3a36a56ebe4aa3bbb071e2a8ff71a6b930ba2dd73e53ece54103e4b6263469, 0xbe726dfec25c9535d607f3cd0bc88a56871c559a6124610eff6ab8830e85576fca674fb2b19d3ca28c82c2a7), (34249, 0x25ca0b2a3928549fee7c1cbcbb98e27a42a2a38cf158e7abc846ae90b5be218410441d187e15dc1ed27b095fa, 0xbc1e27f356586e2ee16782f4b385e0cc1c98261bfbf2a231111231651c1833a569002eb52ecda97edcdfe4bf), (31737, 0xe466b29fc50407c6527b981a80cfaf3e251be6af66df5d41fdf8a4319c945a37160b2b372b43cc3e08a321c6, 0x19f12c24c31e87627ddb1dfe962cb1df1809c63e731335f8925ea94f9de321bb4c1c7478cbd05f46ecb181f7e), (12414, v156, v157)], true, 0x2681452f0d75dfb58507cc772862a5cffe91b8e245c5b8a27672a6d68f3513ae6cf97aa8e1138758c293fa9f9⟩, ⟨614671002901, 1, v106, v107, [(2, v108, v109), (65277, v110, v111), (59225, v112, v113), (54818, v114, v115), (11076, v116, v117), (36350, v118, v119), (53981, v120, v121), (41181, v122, v123), (62270, v124, v125), (54964, v126, v127), (48067, v128, v129), (21280, v130, v131), (64483, v132, v133), (32178, v134, v135), (22517, v136, v137), (50310, v138, v139), (63652, v140, v141), (62994, v142, v143), (8103, v144, v145), (64985, v146, v147), (31159, v148, v149), (4219, v150, v151), (13266, 1, 0)], v158, v159, [(1371, 0x2996456a1b11ee252a927fb7541423ce19a1745be47f8c7336d5db6ad95232fd38232564fd7b3b7912af94ca3, 0xb7af3fd2b9ba1a3c9b67f1d0c93d3b34ad6f069663569729bb1c4d7ae750dfe2744a86b8ca6ce8b9c8b13a4e), (64235, 0x2fdc351f5e4a00dcff34eb306ac17f516f650948e81ccf9d06c301eb4992529afd5f00b24a3893e893b03c285, 0x2aea29d12a93863a2922d607b46c4a9f853cc596206bf4b9c9d4492ca783947a98a428912ec826d44a7efe134), (9093, 0x1104c095c1695e39269e7888c0c196efc78b9308c2fe3af2be13bcd49b95803c8b7d506ce8e1862a6e40ac1cd, 0x577781baa5193461a8abbee688d010f031696f0b5330172ce5e19a00f218d5b616560a31b3dd7b9ea64dca4c), (35006, 0x10583f75aa73bde5e30f96617ec81f5a8ae81576e521fc6899fb0aca91c3c3374b53b2014159c68fbe0a42105, 0x1f6f6a5d8ba82d64f54b17fe46a2d224dff616521cf0c0002b287610177224f724571f6dd12d10e0955ccd43a), (29304, 0x12bd452b3002f70c61159a59df3829a71cc50f166fb46cd2f40bd6ddc4c4a955dfa674180ae1d83e777654c33, 0x175b5ad0f6d296fcd8955e27c99d61930d909b1fcf09934be24726f2f97899ccdfc1ab853177086919cf302f8), (16194, 0xdca961d56b2da99193424548d0ca75f4f2ef96de1acd74c04fe96f919cbbbb106ac1df758341eecfca933aec, 0x10b1eb41cd35a758695fc68f7625b3c66d5a117b58ed52d00a33cbee10c1d6ec026b2d86ae91c0949394cf6da), (58183, 0x2411395edac6ccb54c5aaf5b8b05f34106b75801058ade71a73d7570a89bea1b494dde7a7a4a58ed4dfa3dbca, 0x245e8e507762ffe7eb92f42c3d9fd1789136c53a2d25b17d99b6ecd5ff24da3f5978a0e811455e701d41650d), (1844, 0xc1ba6e89fafb68ef9ddf96ed81dc6dbe8ab0c194bfea782f753330e62f8e2439989e4f3fe066115c1c6c209a, 0x2e672598e209f355fb5e21a77047d0fdc2bd081f721f0c19c4bd7d239e8d4ed1de811c1c6869d9c062f328b9d), (54514, 0x164e95cc6324c7790a6cf41cf31243295d72587f478ecc7ea04674bcc05b749017bcd95f52ad7cdb81d1d2a83, 0x136506e3a4dfe56461a987ad6d8750e6e660d4b4d1fb2a35340ab2d8905db860539c3ea119473943259f80d24), (36193, 0x14cc29f5f0ae82333ae5460eb37161e4d72c7c8b434c7827e1f19332efe1ce63d3cd775c72b7217629b98870b, 0x2ea96f16c2a0fabe742710b83b625de92931c0389f6101d25e4555294fdbe9af21c3e13cae8dbc1d9244f4e3e), (12565, 0x3399d400ee8d3bebfa6b113d05b695dac6b2fd5ee18d2fc8a26ace8cd3accd3f1aece231bf05d748ec169047, 0x42d59dab02354579a72b4ad4878743e9512353b6dcde4889834bdd3f54041f7e4d9caeae156a284b2cedbb54), (20077, 0x16b3cddbc3ce4d741d33712ece62101bf1c4ee889ad4251b8a947c46c261de7ad396ffa25adc94a4c3a09e352, 0x9c762e7f0e00ae7c697845099addf105608a9975f95f75162d207737784762da25bd9068b042aa85535293c8), (32087, 0xca3535b9621df7c9f56d27452b56c1c637c916740b4deecaaaad638df2e540d7fbddce01423fb1f23677451e, 0x8d1f7b2daa37f75971756db96d98d17d1be826289316548a1d54636a29b5c2e6e2c9c7bb81e86755724cd4dc), (49439, 0x2d5ba5bce9913948ca052fddf9975113c8ecf49ac3045b0cba6a0379932b811fb48ca43027ac04ccd20d79eaa, 0x1ea170b4f1fb5bd42457f369e34bf6bfe8e20c437170e795485ef7ee45d7c4c02a188125efbbbfb71cff652ff), (18327, 0x27b57870d155e661b56775b026883f87485d88b699a6483d278d345c919d13ee0950476996db1cd6b054bb269, 0x4e035e2e816d5876303d9a09b47384c14f2f050808d6a4dd99fa7da572a322aad80baad78794f421683d1c80), (26517, 0x253fcb766968d75c13e56f9fffbdf9f6cea5322d3327fbe3f0f3535135422d43197bff6a4a5b838494091c4ea, 0xa5fb39f5d74369dec81e54d1275fdc2e9ee99b2326d4323b83902028f8942f4ae1ec0feea4ab2ac2f929d91a), (31644, 0x221bb41e88f95845ff03c54b120dcd9d1e82221fc0452bcb2790432b984fd2dd772a487e720381684e88f1d2f, 0x241615a0c002ba847e53df79d109d64f4238720aa54125361f1b54752870dc7c9b8bb6200702f314abde5ae12), (60107, 0x998df94351c884f42fd6a822cc7bb30d7fdeee73d20ef2905f2f45cc207c43276577ef106d1da56b0009e790, 0x9dc35d192dd77b2caa04607bdf2fa92cf4d1736b6ad3a74f7b8c32aaae0d32ca28668e369110106c346bc15), (6635, 0x1f771be2a5941222a0310d60da4ccd738961d4a430e939a655411a09508cc2b13f42601c9e2792276761473be, 0x2500a1a835600d7257f5354a8f85939f55fb0b6f9ddfc964bdb07fd3e1bf307914c826b29e13d9409266356ab), (60682, v158, v159)], true, 0x1bc352f98fb1c7d4325e6a3f02e39176bdf559d43f3590945a40b4b13977b1e227f1adefaa937c42a38e522e5⟩] rfl (acP pr_0 (acP pr_24 (acP pr_126 (acP pr_127 (aoP pr_177))))) rfl
    (Or.inr ⟨ltB rfl, rfl, rfl, (Or.inr (ne_of_nbeq_false rfl))⟩)
lemma pr_253 : Pr v160 :=
  @pc2 _ v92 46 (ltB rfl) (ltB rfl)
    [(v92, 1, 2, 0xc201d16766de480dda7682089ce277e91447e4795dcace74c489b066d5598078cf05e324be90cb460d91342633e)] rfl rfl (aoP pr_248) rfl
lemma pr_254 : Pr v161 :=
  @pc3 _ 0xde936dcd2490301e51964ead86b210e96e 51 0x9d2024650cbcd1af6698c784737fa29594 (ltB rfl) (ltB rfl) (ltB rfl)
    [(2, 1, 3, 0x11bbf15673c3a2cc9d481ddb7ac67bd6da9d3b52d34fd048511927bcc6c02789c58d75d67d54174ff14a8d044780653718b4d7), (3, 3, 2, 0x2cf6507d830aa8e5c2fa723c75c22c8f50c83718e020c4f6aed9d5f61b8b6820fc5e9c1eb040a614c06c1cb785bd25cf7cd08), (7, 2, 2, 0xeb8fe6f538de702173e11aed48dc5015d934fe1684a6f7aa87f29c9c8c85d125f09dec9c7f47876aaad733ebd8fc24b96593f), (13, 1, 2, 0x1aac8f1cd4e70baf05a901e29abb960774b4191c0d5281365fa4958e52e05260c65921b0d781dae8e11e3939a98bd33c87dfa3), (19, 1, 2, 0x206516d0687588fed4474e0a6ca23ed447193ca179b61f39d954e9ecfe188dc9ac033be8747cfe58f888a0713060d7f37cdbe5), (23, 1, 2, 0xf795eea7395474f4f609bff9ccb562a0f8fa39370372a4995c6b15c93e51e1186b76c8485c20228bccf4dfd3154771ed298dc), (37, 1, 2, 0x8f2fff7b989b7c9a48db58341c36bfa0fe74ff41b4ee6981077a0fba458f342b0bc0c5179ed0b59f3600aaaaf731b44e0635), (47, 1, 2, 0x2005fedfd9d85bbd2744cd6a357a3a3effaa4ff0393fa37a9773cf872881c04147ed22d1dbb88968887fb14baa0bc6f64b87de), (6163, 1, 2, 0x168e8573f6e547adb2bdd54d09f6025a6ad65b4651254e18109d2f9bec491482a13615e563276c9f19065804dd1fa251cbfca), (626752201, 1, 2, 0xb27dfc5787b4fdb0aab49950a4759f6156b312f7ad2ff74f45322197ba376937b7c773a31a7ee858671d49356672a92be4a62), (0xa68ddf17b496fbd, 1, 2, 0x21cf190b3d773e291a30c8c7fdf7b26225f9b372fef6af5218a4b9ce5d72f561761bfcbddfba323fd914ff63fcc726d89db3a2)] rfl rfl (acP pr_0 (acP pr_1 (acP pr_3 (acP pr_5 (acP pr_7 (acP pr_8 (acP pr_11 (acP pr_14 (acP pr_72 (acP pr_153 (aoP pr_200))))))))))) rfl (Or.inr ⟨ltB rfl, ltB rfl⟩)
lemma pr_255 : Pr v162 :=
  @pc2 _ v99 56 (ltB rfl) (ltB rfl)
    [(v99, 1, 2, 0x281b01e559515a3234e67658d6a634d36da6db12cd7b35b4f0abedce316e76f5b42d0c5a79a1647586df612cfa5ed99a0a2841419d4fcd90)] rfl rfl (aoP pr_251) rfl
lemma pr_256 : Pr v163 :=
  prime_of_comb (F1 := 0x3ace16eca8385503f9e13d1a921d2d) (F2 := 0x4926b2e9a60cc927a7ee25f30368) (M := 0x10cda839dac105b27b5f5364691f58b27fb36959bef8b909e1b46a6148) (r0 := 0x4b7074aeedc0627430ba634b40cd10ea4f72d22b2de21f81ffdb63bdf) (fuel := 57) (d := 3) (invD := 0xa05cd940daa2c6b234acd76cb8605fb3cdaf4d169ab5d4df20a472c5ee4c5e496262213967a91f9125ea9cc52c26c5578c45fc749ac4e94745)
    rfl (ltB rfl) (ltB rfl)
    (fun _ hx1 hx2 => bezout_lcm_dvd (g := 1) (a1 := 0x3ace16eca8385503f9e13d1a921d2d) (a2 := 0x4926b2e9a60cc927a7ee25f30368) (u := 0xa4351e6ca788d5c9c13a85f710b) (v := 0x8400f54953f9f61558f83a60ec7f6) rfl rfl rfl (Or.inr rfl) hx1 hx2)
    (ltB rfl) rfl
    [(5, 2, 2, 0x4adae5a0229484c86b3c5b3242f7c38203a5d498cd54145ee02f9b72c089a6609855860a9da657f5d7985db8fbfd7a3c6f3aa9ce9470d1ece2), (7, 2, 2, 0xcea6f517f22bf6fd06f3f82315e9af53f454aad7ffd3560e3c91b1159bebf84808bb431e1f2a580b02e7d60d370d79b6ff1b64b6a17251221d), (13, 1, 2, 0x36de40d4644c043ef4e53bd2100326207e928a8b512eb4fd4289eebf5b36d4d5f3aeaae3fcf52c585d0cc468bcf5ceac6902f54f5c99fe42cb), (17, 1, 2, 0x6a60afbc4917a6a908a2fc56918a1c9bf62c5da35df29dfaa6aea03f68f7d74411f2ff0544cc474c3aa17e3a01c6ad5092660c00c89ddd4779), (31, 2, 2, 0x2921ed73c7ffe4b39e05878b4b63d45dfffd95a594cc607a6a118006cdd0f71b83e874cb824a9cfbae1d30f16492f1703f75fc7b2c22de91ae), (97, 1, 2, 0xd1f70c771407d3938a702bdaed6f59eca7d4727b760d87c11d4ff80cfe351cae7ec423eaa0f7be794a1cd8ce27497230e4ba36f4366e7cb3de), (696438947153, 1, 2, 0xa9ddbd8ef8bb0e3adabd6fd5167e4aa8d305889a0405f2f23127fc680174a64f4307f5fb9ed7844fddf683ad707a0ccbf99ebe361ca4c98a7c), (0xfcce6105b99, 1, 2, 0x1239a5d006c4c6cd4e356fbc2521a7831660236891c301c6185b00d65ef5591791bf398bc94faca7e4bef9be99fbdd43c2df187390d9906db4)] rfl rfl (acP pr_2 (acP pr_3 (acP pr_5 (acP pr_6 (acP pr_10 (acP pr_22 (acP pr_178 (aoP pr_188)))))))) rfl
    [⟨2, 3, v164, v165, [(240, v166, v167), (35653, v168, v169), (57671, v170, v171), (62506, v172, v173), (2895, v174, v175), (835, v176, v177), (8980, v178, v179), (37007, v180, v181), (36276, v182, v183), (34547, v184, v185), (41448, v186, v187), (4287, v188, v189), (20144, v190, v191), (63148, v192, v193), (10469, v194, v195), (29325, v196, v197), (28179, v198, v199), (37681, v200, v201), (54811, v202, v203), (32175, v204, v205), (22968, v206, v207), (57323, v208, v209), (10178, v210, v211), (14888, v212, v213), (850, v214, v215), (26874, v216, v217), (44776, v218, v219), (10077, v220, v221), (60136, 1, 0)], v165, 0, [(120, 0x7faa9a281d4c8c0f033439aaaa6c290591c49670d90b4396ea7949981, 0x49b54f2553d33623e59f81001f40f7e63e774afe5a16cac63ab917c90), (17826, 0xc32098bc5ec26feae48aca06cb590dfed2a88d9dfe52d6f26cfe0658d01ab9be04f2360ec567f2aa28eed5b3bc6badee8d5708fdfefbe75be, 0xd1ae19d221fbe59dda2ce69f14e2edc4d702cc18992084e6790ecb4acaf00ad16d1019ff0f83ccfa7a64d07895608bb0b04a90267eaac026fc), (61603, 0x4dd6d291894171f4d090b8be40d1d3107dfaf8e9bc4f76da8a0654100cf9218c740632497c80d648e1056faebfa26f19b9b122588c42afc380, 0xe427bfa15d350ed2061cf11905c5ff66d22182e09530f1799a4ad219f3466808cf34cbdcdfc64c369425b08467056305d26b635cb642df9376), (64021, 0xac734d36a2fd5ab04765c1d027a47d40444976ce3a73cf39728515c68ef8da7e655927e5d75c9723dbf35eb98457e91d0f210244a63e6f29a, 0xa40695b13a6ff525f1c9866e5fccbf7ae0362604d926e42fd6d9e2dba97b270b987758f892022afe5f20ab5c29928cde5462e67808563a762a), (1447, 0xcef967c221cad63bae32f0d8dd595d0b5c9695d3b0208566f761307a74a74ea89d2977e3998af087e30b0bdc35befb2d87d75d124b5cbaa339, 0xb95b5f0d3c06df72f881f7e87ea34d150dd039bc136ca331345e055a3ab796c35872ee6da44c4940faca012c90f6472c7d80884b753d2111f1), (33185, 0x52e761226617ba6d5b895497e15a2d54006cca90310fc50faec004960b13a83ab209fb81db14da85a4d4d5972068b9e8ba2ab8e4d3f4fba40e, 0x9ae2c4655faa324e797d0e63ecd59814407f878159a8fc7e79429c5c2e84e81b57ad30c6be27db435f0f9d0e5cb4d4499fa1e4b0b09fec02f), (37258, 0x4502e66cb2c320d9e18c0fa3340bc86610daac38202cb2aa542081b1b3170074403ae1cb7986e99c528009d2d076c89fdf3be34d8b67c70102, 0xced42b61f2776ab261f628d34f2520a43054d39b4d6ab9f194091cc9126e3d4403e824b0a17e66f8d00c916d1ad731f72e9a91ea0533015758), (18503, 0x8ba849b0e5684a201ccc4d802c792d3e7417ae8b4bc100b09fb1de2aa0cb3b1cb59e95d0b9010c0bdbb03d7365dc31e16fe0f5cc1befc65748, 0xcdba707662d2509320dc09226bb81214f24b80011413b0f45c0d8d5045dac80a269e8f67bf326c7613957837dbbb141f57b677c28d3dbc2e30), (50906, 0x8f11c82b31833cb93355a18a0df612d591d4b79c0d9ed481e9c5f57242dd5ed0746448d22265ce82d4b899c20b70e95c0fd5e3778fc7985443, 0x22b123f2fc879d6954435fdf60c8200a91696e614746426a239913a39fa607ed42a3cec1f117c861fb1c21cdf17ae1defe6b40161f1bb69437), (17273, 0x31041a9deab22d5c102b24a69d890046a16c857cf81eeb0c674941862e8ea4325f273b75fa7a6140126bb48b8c46307320d4e26771f929cb40, 0x774b13584f8461c0b0bb68b77573ea48c1adec1e8023c3f76d3966e081c6ecadd61730de9c6fcd6ff1a2ea0f7e4aee7c9108cdaa1f9b82b884), (53492, 0xc98bcc4b7a8bd41fd3e907bbb69d5c961866dba9b7655e885a8569811570b7bc6aef91e5497a80710db3dbeee23a64d5196f3f46193e5852f3, 0xa3cbf3f5e3462c9da8484bd6f95a074f768bb0983bece7beac700eeabe1a998de3349dab3eac4f9ffc14506dedf5c5dbd01c2afe17c0671adb), (2143, 0xdc6707842a2216c4975c47ee72266824cef39380d91c5bd1f129d10a6fad1bb1ab993fe449f06e2de7839e8d5ba94af89cdd5a44e6b4c0ebdc, 0x22916d66b38d1fb125c069c26038f5820306a0b8d1f025cab3270857361c869b359a458d403f89ce49671db4806315de7bf50d7f9f43508e82), (42840, 0xbe7a38c2e439810b582fdc5e7367c299880a125a90cf4f3ab936e73516703c83bc7d8d889ca739cdc0714c5e0f2255517f130a1595c80b7a79, 0x4774ce02006abca018f0909d2591f9e3228c0b68a6845183ea07ed6b410e6d2fffdea0cf5e4d322aab131cc4206181ccbeb71c43a24d9278e3), (31574, 0xc1dd1934ac5b1ebd2eef0a7c42f376e4e5bfa64da7fd6b47c87638afb490f5a9ff5f9fb6156c139fb44bb067bdf7eddc10efcd3d993c80e8b9, 0x1472451a0d76f7df46f9f6d74dd618de408144ab7244397ff9f35aab6662302cb782f5d30f35676dd71cdac08e395b37bb3f38de1d6e70b7ca), (5234, 0xf06141730f6b2feee33270b5f51ded356b9bf5562e2daf954169061b2522a3d8159a9ded539d8e88c2223f3b57d57aa63940e2b9a7eca0b257, 0x625dd95cea5a3ecf156699dee8e1844a1af143da44050d0ce603599f8b118a64f698635c7bc457bc74be45ac6bfe1217ae6c8455739cd1a14d), (47430, 0x25e3d8c572d30a846fb67fa34fffa817a62ef52a181e9377aabe8374d9bb93e5de1a65cde21eded96efa1914011ae6e04451bd4ef15200c9a3, 0x77af1eb680d9a6820b68db02e592f3d3302413a85a8bbacd6d22349b0b84fc9519ad2ed8dc0cfce630a7d73af758c193ba3eb0d3db069df25b), (46857, 0xc7a76d0a509c6bb992b9dbd891096e657e768efabf446d98a7871e13721034f20d79b84976f8605116d894843769dc6895d71813c1ca2dfe3c, 0x2e527c335cc89509e1ffa63cd0dd1c16e107f2e89120011fba76be3ddbe06c52a1859ce1fcf9d70e7e58dd2516264bb6d8efe7eea3cb453882), (51608, 0xb19559c117c1b3781163c792ac115315a44f1eecf8bdf753e13a74445e79de9f8e571978ffd8637be706ce3ab0e007b75b35465a024d6a96e2, 0x3b71ea4c9a31f61ee1a604c063f53a61b1c15fd51724df518e51aafce1d9c7c35002f389d90bd899fef572be79c1333ff84d11c5b7675e5160), (60173, 0x4771cda51270ed36b3ac14395f6e0eb70f66a4dacf2b8674a69555b8a3da3de670fdb2906a1f98ea42702cf3836f4c0a4f148da39ff04406f1, 0xaf782676194e1b14754d726221d2d4f5691c61f05a1922072b613b3f707f4713df67175475327cd4832eb1442a2376965ea41b3655f56d3158), (48855, 0x26f2c5b22c6ba38bf05e282f40c09c6eb46d4e1d11100021119d91198221e2d526240c6b51b0440390aa0b9d120cee88660a9a78ea3cdb960c, 0x68826a8421f14fc3a4b30001661ff246ca3a673585043f5b4aed55a811eceaa2c8afbe3f9c9ed6cd6a5e125b2f9571916ddc0481e20a2ef59a), (44252, 0xcf19e44af11237a9f5018ba561477aea167dcd1853373eb16f370417e8edf92ff552d849d8123e54f852cbcf9be5a70d31b628280509da7bbd, 0xde87b1116251901006b38a9587c01fb3353d81347c39446f117752045583812cb3a06208eea1cae0498af925739d41f7d580bd72d73781c446), (28661, 0xd6d562a35325133bdfd65252ea9bebe71b31d003052f47ec6e634436bd8d0e0f68209539c6569b3d10ce935aba1402f9360085bdcc132cd95e, 0xcb8eba78e75c9d9ed51e73bc5b608306caea9f48993dfc529ad53085cbae3fcfb6a7d51fcba8b958413579568c34c1ad2b36b8fd24034b2a99), (37857, 0x8c8ba494250f8bbcc3c67e6407698f6fab60185e74bfe26aeeb97c78fa87173dbcd9093d9dac98e55897850b8cb295e5f72b861bc4c0fd8cc6, 0x9f7b6705525fcfc701400edcdd957218c0a7f3a3761813df3e32ff67585dae257e42335eb954d44386fa6e4e4df024ab37c2639f321d728c22), (7444, 0xa0fb2fd3e2e454eedbd5f6005cd4a265c556b1db58dc78a558555db1dad76096ef622be211f0cf3e08fbddeb4ede0f96474e7dfcd7df3e8c69, 0x84f5f4a2bec21cc78779d15d7ed86d668cba2ac0291118f12b2ef253f0f961ef6258cc0eb04230454213be4d328ee037c865465797835f54e1), (425, 0x4c637a1999b939c6fa1785591a62af1779246ee4aa55a2fbe73923f23d87a698e1aeb0dbfb91aaaa08b5027321cbd8cd801d8d32db35e2231b, 0x31ac933e0676bb523910842fae070a0c132f9c887141a6804281b7c26bf0af527e8a64f0e322bc40280fe1efafa83e60af797a1e9c40e344f2), (13437, 0x94f4e63ed305ba763ec8fd3dbad6ee6a893a121ad7dbee46ecdf39697560250b880b0f855a4fe411ac02ed7fe97a8392ed38eeb1d92b2ebd91, 0x69a058a946f80003abc7da2f2a926d11db266f7ccfc2369272a81c72ab9cea2d5d905e248d42d8e3fa6b138f47f711e704b107062937958d58), (22388, 0xafee9c8433b29200a4bf1dd74b4ae37d5cf50353be7723a4f8348113f49cfe01c56808e6bdbe6d6f54b1c38be4becaa7c85884fc3957c46ffe, 0xca1ed3dcff64287562700c10b3e67172d4f8f91ea585a139be9bc88f03037187703b8ddbf4d18f5dc5a19f581f486529fed80a6c3508614a1d), (5038, 0xd19e2048d2dd35758fd75a8820e25c1cd38a31e7f5a10393a5ff3ae2292ad4c8cbb774e09a01091d0e7c35034970a24fe9434516c5847fd44e, 0x816da6c2044888b7d61189b66ab613a3ef456b1683e21efb50bebb2d5adff541406f95d181f8ce8b55dcc1dd8c87e1d7b58a34048c93801596), (62836, v165, 0)], false, 0x7845a2f0a3fa1505a781a1918a4847c6da4379d0f4085fa7587b561472b946b709c998eb0dbed7acdc6ff593e11d1401a9347d577413aef573⟩, ⟨47, 1, v164, v165, [(240, v166, v167), (35653, v168, v169), (57671, v170, v171), (62506, v172, v173), (2895, v174, v175), (835, v176, v177), (8980, v178, v179), (37007, v180, v181), (36276, v182, v183), (34547, v184, v185), (41448, v186, v187), (4287, v188, v189), (20144, v190, v191), (63148, v192, v193), (10469, v194, v195), (29325, v196, v197), (28179, v198, v199), (37681, v200, v201), (54811, v202, v203), (32175, v204, v205), (22968, v206, v207), (57323, v208, v209), (10178, v210, v211), (14888, v212, v213), (850, v214, v215), (26874, v216, v217), (44776, v218, v219), (10077, v220, v221), (60136, 1, 0)], v222, v223, [(5, 0xf08b45e147f42a0b4f03432314908f8db486f3a1e810bf4eb0f6ac28e5728d6e139331d61b7daf59b8dfeb27c23a28035268faaee8275de97d, 0xf08b45e147f42a0b4f03432314908f8db486f3a1e810bf4eb0f6ac28e5728d6e139331d61b7daf59b8dfeb27c23a28035268faaee8275dea16), (7730, 0x44d6b4ffd077af553131ecbf3b120f2d80155a5d87ac498cd0f29874c61d7cad16b86396eb80bf31f23751cd89de615a5a7751884722a22d79, 0x54ba648fdb1d0a17a636e7693fc1dab9daabdcdd8fa2324b3cbd184ac238dddf3cb1e32fd5ad7b53e4dee4424051111c2ae2cd5325604a7a92), (33297, 0xe243c3fcae908286d6e76cf47b6f45cb2e6afe25bb9bce89272b7611bd6c279183cb8dba93785fe567a0529940e6b6baa2832637725551c601, 0xd7bc4466b8898a42c4b3c627d8ea16b99677ec8171973a56fda8f860b4f48bc7a3e43fc1552c6641a0310f28c1f35f2a95f51b476375c9965c), (57105, 0xd2c6bd7a2f9a35bc76c471fbb17c3c2c57acc48b4e030a877d71a9846924ce2638304f637a4830ee322d4ecc51aaafe22ae1764d0afec844b2, 0x7fedad2b5d7f3dccce86e49dd8014d3e1bbb2455eea0a9547c5f11a221d87022fd77aa23b6af399c990c0faf6a11594a33f0aa1ab8db0bf652), (15399, 0x567877ae81cf6ceb3a636bbfbe7e553eadf6f06429b4dd15b958dd18b231a3cfb6286f8d6ba2673f2321373a1d8dccc7f3b0672d2b8426ab30, 0x48cbbe295d612353ece19b06b83c8a441706c59379b3fab007d33b4b56d088b09f12cd9ca4d906c411d4ee4897170ce02e8fe004d3307cd415), (53004, 0xa19f0b6e28aa2f76ed71f3806530baa4ec71d271659be42a24b0cc7bee7f1b701aafa1805fdf26a10a9961fea8e340ae576c2b42a30ac22d99, 0x67df2ed0099d1549a4e45ee16f8690a9d976f58b6b505f321579c0f1382f01253030008c43df243d58758cacb78d0a346a20881af674b83fc8), (21106, 0x9ea8303f1e1845561bb577f1c1083fa1cf3888adc22fc9185930511d0089aec7ca50321a37de4c17d8edcad8bc0d7b18f17ee337f2053a00b7, 0x7c548701ff9c7b4f80a9ed5e8454e3bd573098e4fb8cdbd9eb66f4868a12bad5e0dee2843aadb2bdbbc0d536b2965085909af9655e2ce31785), (53773, 0xd0f9f8a34097d023a0e6278727eadc00a13f56aa9a624ab4497dd4cd1f5813cd54dade1db010b66c5a892c99f900f8d707b00d0b55b557ec41, 0xc7054fa878a2b8e39fef114118a0170c0d92e55bb5b974976fb75933a0b536d924efc25c849774338278cf82b2754d034ea1f3bd78268a0d), (62124, 0xe3274824242ec53209a731d1c492a14510090f2e276ce3a55ec15796c07fffb67e733898757dbefba40624b47986dfb4fc1e1e8c837d74983a, 0xae9eca5826f9aac02cabe7ec4564f529cd9b1997390e1b87539338a034741a973b4add69f458ffb2184cae2746d9bd0ab123860d0e16049478), (45355, 0x1d3acd82a8200d6516cccf8fba436ab289f067b73018d93fde754ef987bb70bcbc70573678fa87cedb0fa0f80dc9658e7efa9f975c6322b0c0, 0xb7797d970eebe97c55057a8420c917038c262b28d796d69d1e8c93e310e1a5dd6127701fc052287e1ee4ac7486303ae81ad985a48de3ed8d77), (20403, 0x8b9fe2c38ddb0df16f52de002f89d553e534e50ea563d4f2e8e3b6c892e61da134f6658815df7e1c82851e12e000c1e256253dd581caad9aca, 0xe6e2af2df31ba9f3812d9931ca9e0dfedf04849204e58797fe0af99c3b74538c1088f06fe8c23f9100b261a37e405cabb4eb8f507b09cbdb18), (15429, 0x7e4d8dc623cea37e9148e4e1a85f3a72b94a05ca4ffe834696399cae975d447d42259fc145bab3d10787b59cf56cee0bee0b32ee5b4d003c7d, 0xef6c0bae79a1bdbd59db16b1213cf7aa4e431ba327ce334584e280910ecde9daef9943bd36e0000a23bf5648a58be13a7f255145f1c076dec7), (28316, 0x76af2895f69bc1de521be911bbd24912fa1d57f3ed4f1905d3d866e9522c985c1c4f1570b1a35b144e31e5da79d24ca2078b911309d100ba83, 0xbb9388335eaafd1fa79581a642eb9058c8106989dfd0e345d32bf5b524711244e2cabf8448ac2e6062c2623944b96f33cf3d99329e92d45f87), (18076, 0x67f9e2e79c5f7e6073d90a5a91d16b5522e67084785d53c8fb3d0702d2a6332c729a5bf3e670365e4be51ac065c860692a8a93c4c12348291, 0x23be028b9e5a89bdf2ebf21697de53ebe8af546d7f985c6a294d38abf00751d264ff514b95118a1bfc25774a50edf8bc6c6ae893ca8e6b9f0a), (11377, 0xa7c64329689fddc7984973797e5d1fd0cfa71140c5dbe568f0a14e2217d4efb5b5e64a30c433db692598c879cabcc0ef7d2b5110246d035912, 0x41641a25b790796ee79240a36b7ab738a2180897ed6e87b751011c59536a29bad476ac3ab5387e4dcf36bfdabd0328f7cfaa1ccd556c997072), (53610, 0x8dfcca0358800fc501f7b938002c34c0bedf85b9903c98d3fc108f4d52262d817a8edf48255962749fa70e8c782161aa85ec8852069e45d74d, 0x62d7434b456b5d671bfee805b25a8f3ff2a47c48c462a7410829ef4e1c90f61d886a3140a65b1502c1da0c37bb5993ca407eaae9c2362d0c2f), (32670, 0x2b60e533892d7ae254f5a64389544cda80a87a97f9a59eb3307d5f11c24e014d0b64185f2d5ac956ab55db16b9fda95f47365c1d2b9b9d5c5b, 0x3a28b43349b195d379ff2cc3087c57ce2eb9bfabdd720a67042d3fa6f2d14f4f631e6cd024da0b2f4fedd38e5d7124663db8cad6942f7eb708), (24506, 0x41f1f3e2d4a191110754e4b25292cf9bb01a71664e45a19f3615251f4786d5b0a7f64cf52c91c01b5b627be31b3f34c72a0069e6594c6aea59, 0x801943ba235e0df1104f5f579078a505ec8c4f5034767169b120acdf3e21caedf18d44530ac608aabdaa95445e039525011120ce6659f16167), (16504, 0x9cf35695f794d4e63d44a7cd1195e563664c1fd754e4db7b50638f2f721347e9c84df1704545072940579c93e38ec946d67df91c459e8f5460, 0x766bc8aa4c5043a00b4b9fee7c8c75ffbda8d3fa87e72f3e143d1e90891e47c9c106210e08a06f3b467d79effc9918815d2683e9b682bfd247), (27177, 0xa4c44d589bd97106b02ee5d2b2368361c8aeaee46c8dd0110c0bf26702db2e0d2fd54a893ff716a2a3499dd20740547e2b26417be96b999a4b, 0x2a03dc23875d19ae08f1d6a19ea889a48167197a21d3ece3a8b2cbc5afa1b2c6178b10be539b6a6e2a717c5335a84498c9212f685f3ab81a6e), (56264, 0xba2ee925292566b0b303cbb15014184bc3d92f1e453ba8c0e436ff2a0237bb7d3d26b7824e44f39ce341d69e743b3e03e38a1ce4561a81bb54, 0x364523ee46acd343e8e8464e02cd742863218ced8be48bc174c0f4743f22e1d40f411b28753c54ff446b473ba64c9ff14d98529f559f39d4fe), (1219, 0x2187534602da96a799e8eb9240ce6813eb675b6de791c0b09201fc6f85270225f832dc02620e6d23a26b98edf22859c90fe2e1bd0a80bb48d8, 0xc4c08ac903b14de5e48730247fe01f91c767d9fa2ef6f73dc6afeba7f5ab9f97564f2d129f7b72a94c8a0957aa2d9f084e90282424193eb36), (42048, 0xd5eea0b5b519e3695612cfc50a09083b29b29ac67a705fcb41b17f5e1473f06f4bcc1e97e5836dedba48ba66d2fd92f18684c1733a1f5c954, 0x6f28b5fe4469565b3b9295fb4ebf806dcdc2ad473ed324c2963451012c4f8ef95903569768253ad9f3f9afa397c57f8f42066493c68e458f26), (3105, 0x1e524759b3b172b39c5941839593d5b4b3e7bc157b2ebc5c22b4aeca9a24e83dfc971a7e68591f2d3931333ff5b59bb062161baf14857448bd, 0x8461334afb58d65e5833fb7d529bea84c799946320fbd657f1182ac256f8afa1ccbe27d1021a8a6bab23515fc3295a3580fa61a08736517ef), (34877, 0x9b2b7714b4e6fb2e0f386279aa690bd0fc048fbc717406bdf335e9176ce9f024e882f1314359022da615ad9c6e9774205e29a5f279c9840c0a, 0x98155c7626fa7cd6266ece8a76fda77224bb008c175090d2cd035ce5b2517f9f99a3a09fed5ccece2a281e8cac797e671b472d11900497394a), (43797, 0xe288444ed43510d73d816479c364efb88c95ef27b583596e34d9d31438d55d8dc9d9cb71f2634f25b80b921b6ba13ec277cac830e6da22d22a, 0x4dc3e5f76a1e03a98a6414290b913bed1103e011716af13a34b0322add709e917bc289611cd97d19b1732b57e81da48dabf1c3f08d3b4c3ed9), (44178, 0xb14afccb12eeb3ff4647a42f5c82ae011205ff44a3989e280015985b0f71e93d7430c3b134911bb01cf2181472f8acc4164983275e5accd00f, 0xcaa96ff14f9f8d127d83e1a0e2766aeffda1843957d932b64d29c9896415d54085d0301da7771fbff1b44b04b97f885d212b32c109cf1d5767), (36468, 0x1e2cde708f9d1e04d7565c80c0e4e539d3b90f19cecc37c8e2a2caea98b326d82969e1daaaaef2b1893b139293c3ed43a89b32dd1a06996d13, 0x2ad7580f120166d8d9c04fac324a918921abacec75d6ddd0ad4b2680d9b1b4a19c6524538271ec13c4cddaafee8435734f68be9cd68b186e83), (24984, v222, v223)], true, 0xeef365cab844e7b031f5ab359e241d6941bba1f126dcac8aab3899207d667ed5b0f9f11300d9e1d771eb81425dfaa978ba882aa6e1a46dfb72⟩, ⟨2521, 1, v164, v165, [(240, v166, v167), (35653, v168, v169), (57671, v170, v171), (62506, v172, v173), (2895, v174, v175), (835, v176, v177), (8980, v178, v179), (37007, v180, v181), (36276, v182, v183), (34547, v184, v185), (41448, v186, v187), (4287, v188, v189), (20144, v190, v191), (63148, v192, v193), (10469, v194, v195), (29325, v196, v197), (28179, v198, v199), (37681, v200, v201), (54811, v202, v203), (32175, v204, v205), (22968, v206, v207), (57323, v208, v209), (10178, v210, v211), (14888, v212, v213), (850, v214, v215), (26874, v216, v217), (44776, v218, v219), (10077, v220, v221), (60136, 1, 0)], v224, v225, [(6253, 0xc150948cb4e47e0ce4f173a390a850bc982a37ae4e5c493a8ab3e38cef2692299b2299c52fff7114cc67bb3e3cc5552dcc65abdfef7cb9f462, 0x5d27af3f9d1f89b02c0c08e686532d2245fca45672ee6852e4a92c8fba625d3c4c462cb6ba98654ac6efa084ea4f71b3bf015967fc362f6bc3), (12500, 0x747c12b824983ed8f82859a57e580f6dc7e65a8afd9a96046fcb756e826127ce0097963190233b93338d095fb1c0579d71ed9d15773689dc21, 0x27d5d07d7a75577cddee1b6af7035c7685a0f5c9578e002171d40bf05aeba91d4cd8d811cb985825e539e35ae374e9d28ee6cbf937e8e79595), (63741, 0x437e937833713e312d6c11403f1f2750c5ab948aabf98aa91b167d66d14c6703d2e7e2bfede98f185e39363b2a5ab0c1dfe9cc4e763611d02f, 0x4ab058df2c010b50c3249f4728471531e7fa11f33e5a9e379844e19b9611e69b5d8e1a9e2edc679bc8dc759752ea6f604e3bce77818b171897), (4706, 0x7094ce1767c1259504b89cc9f07086d89afb5d6c61cbacf7b0aadebe0f5d2f61c4f0d8abff5c8c0a9f81e6942a423604b0de4d7cc8fbc0d4ab, 0x1587d59926fe1dd0de69a8fed1929abc96cabffefacf564bb754ea7d0ca08323f0dee307ccf37460521e0a608bf79bc91a57b128edc8525b75), (28206, 0xd38458e1cb5b26487e47e56f2439baab3fe2e2e83163b2ba64da9b906a49ee0df0c29fb66b519c820e9b8a35f10e0d42516e69c8fc2d654193, 0xaf99d20557d83aabbca5a758c1ed3c771691cf0f2beabfc73f062846406692c4adcdc7d7dfe5063c3f340af04255da687ac6e49be1248bf620), (1797, 0x18511250468912340e320aac8a720b7e23e36b295dc8f26ea06e531dd0a2abfdbb22ae33d86bfba2698118106a971c55ec2b06423e0034d0a3, 0xd2a82f642efaf6f2cf2f590059faab1dcf8afb27ef6903ff377bfd9a5618e3c13c8a61ddcad5941c40da86676e67232790afe0614be04c3129), (18913, 0xeacaa4b27fbb5212a63821f01d17cd9a9b12c25b45571c6706c6766c7c9f29aa2eb74f113a0725c2f66219ddf4442963f4ffae415cbe7cb872, 0xddf01bb1af36696055ff818409632fe66378f76d42be7fb21b188d99f8cde42f7a01289783e06750a0c0a0df9a9c5570ef32bb29d7ecd64e5), (52162, 0xd3710bf36dca57fcb1061540d477750053810cfcbe2826e0c0588abe4b2d8247eb14fe66ad86d3dd414b2bbd4775ab58ce0db06d1f8fb6a057, 0x1c2cc2d55de3208f800bcfff222d0c757577b604c126e2c2883f050afdec0e8190f780aad58727152bf20a5886b7b62a67c1b799a67dfa51e5), (28349, 0x773030ad49fc6b478f9e92f14c20f8ce472719857dc35ea94d5999f5184f9ae3e1bcceee30c69504e44082bc3f3ec4564e0c00e071c88765f, 0x5693e226efbd6c4bfac26cc05046eb17ab010ce312a9ba4027e71cbb5e39dbc5afd6b8563b18b6e7fc171754d8f25d7d01e5194d67df15422d), (24920, 0x77d043a6f85e4a6b7d8d1006c397d3e65ca82c1fb3674b651d1f14e7d2a58cb7332632122c8e8a220ef3466b96a2557af17871e8702b86c1cf, 0x873a97f08e3c53465235b35ce55ad80d4093ceda1b21c885f921a2176df462b184b7ac95c53ed5a2ed8a168ac20b8140a62f67ff4db418d417), (42011, 0x63bc52d5b1e863c2a9cb9f9cc2ac54ed12639ecfa73ea7d762e4a38da9ad47cc0aec38a58fd9e9bcd307581bef047ffc174776cf31d60b6342, 0x485ef9421c2ac141f21fbff070184d69def684cb3e752101f97107d9ba1d6c8e7a69d68eeb2e42b1ac7f43d0aeb9d9149f458a3cdaa9a43fb9), (19037, 0xb53c3d81481fcb11b1ece4349ab6f90c235a9c78b76b98cd9614163fc88a82daf0bc46532f4ca1605b29d64dfc3a55b7b838c582aafa743d62, 0xef892df88f631ef66b15cb518cc018258f5791b9134d3330397b4711e36c7c0e9846765150f5153f4dc704f7857effcdf6060ab9d2dfb6bbad), (5718, 0x164320e0eb7a273160a8f7d61fc21999e1013ab25c85ae99505ef7db481cde8f80fd3f5449443dda624b98bb60ede2db389579c9e71c461c41, 0x4b307fa6fad75be54794bd334ece7dbe1c6686221bbc3d631bc4e3d0f838ac16ee25323ca1d2ae9b2af5e3c1a72175ca1c3a595f6e27381e79), (11806, 0xca7f3e098ff7b5570e22ea58d99f7352a7122e81295352b350a759cfb6257ceb6f5a48d30ad0282e567b002d251bcb823fd7ca4d1338988c0a, 0x49ef1dea9e93097b7b84eb78a87b3e123b1264c65606ee63e0c4a05880a8219bb8db0a3d9ea49ce0ff37649b7e491f8170cb091ffb8e3b530f), (23070, 0xcf3fa39f0bb2700bf4c9a7e6e7e8d5a2d08ea45a8d56451a4e2909c439aac2c58835fc9ea30f17540a401b76aa8ab195542c852169cdb548f8, 0x153cfcbe6552f0dbeebd3a865a847beb72734d6f81134746dbd4c14194fa29b22f6bea82028c4d25e897970d1949e7c02fab5039016b92084e), (7472, 0x6ad0a8cf1fe1665b7cf09493d2aabb861af92be4dd46f15022442ade92e4476a5a3f282038e8835be250238dc48e1653bbf0556841b0f015df, 0x357b0592cb81e6515c93a94b4f7e1974c4ce02c4a3ac3bf064d2f9b06a063a9cecf8673ee4d30fac2c60ba3066d72c1a942b21fb858b1c6a89), (2588, 0x1801e5eadf5189454f17fb078780df54eb2b993024c3990ba963b316fe32b4f1357758f08fac18f9dca6bba316c6571c7bc264771dc8978381, 0x10d640f90900064b5b9cd93904a92460d0aba80158694fbc6237db8cb7521354d91a2f09ff82dc3310487175955a48b97ae5566c61497df425), (36338, 0x4fa74e19420759c30c70174ffd37ec1497ff68474db4eb539edec3325c0346acc42359885e4d46cdc05a669201d72227d24b4051e86249bce0, 0xa1a5b61b7757e81d13cc14d54d75a6285b29eca5deb6848ea7f35571a1dac5435894bd1fcbff27a5ec664e45d696133cfcddca299a0edfcce7), (13140, 0xb747174890b342a5de9bb469c30a387e19c2b2526e0710067af5645a71f40919d7be9f940daabcf033968ab80df67f0eb40329058497f6b8ec, 0x3cb00722b94a8f001ddd1b7d92ac957d67fc4650e6fbcb2ea08e1e4218fadd351c98a0750bc0619dc22dc48fc4763af782da645ebc5047d576), (49791, 0xe913021b6f55e3e551312db5fce6646362deed3b2e420629b8017a989ce7c04ab990c71da98d59edc02c0e1ead7ca7acc3d4d8a4466b11cb9d, 0xf5fcd7e6d6075a4841e5aa7b6702d1ebb7cc2c57a745d33368989429e4b8a64a13c59ecfba29e81d9858c9939e8fe3c19f6716aafeae1f777), (33739, 0xdb23616213fda66f897eec30687a0a2c7f156216d838f94c709ceeee52995e8b7d287bb9189945dba2e995014888141b2d378a0713963457d1, 0xb5f8a07e018794fa4cd3b8e3ba831ab4f649e1330396d69a4d0987e681afd8a5ac0e198c00a4b6668172148a4760ee77bbdb9ef183f996319f), (38894, 0x22c571cab74cb31dafe199a7b55293cc4594bce8868d7d8ea9f89654b8b21c7f1eeb17c015e9c8c0777c32b743f0aee14deb146493d2ec5c7e, 0x2d0b47c7554c8e4aec51a6657977cea89a201fc8c05ad611f6324a4c76ed0108004c6c10f002fd23e094ef079ac8371f8a2b43b0db4079dcab), (6764, 0xca377649361f9fd4c844c35103cf5c98a6e7505d7f6f1d875eecfb9e67b5006837d3732df7980ab6c888f7a2db2f6455c204eae28b8db1cb96, 0xc161d4de2ec4e4d28fdc296a792e0262846e7d637e43abd52c6dd3f740f9856bfd515651efbf2b85278e961b6e065dc3ef9f7c5bdaa80b3aa8), (57295, 0x2dd584f93bc330adc20997297c9f55c31e894b0d2bf1347845e8f7186ffd53918efc2dacb0fffa59de44a2f18e4e10da3af9267432d712155e, 0x9003779c4b52394879634c9013e2d0592b1ee37d83bc927b7ae1a337a205fdfef90da960dcfe49f18073a59f38727d45540333094dc5bb892), (38978, 0x9275cbba069df587654477b5924db4cd595c4c5c48330b287cf0a310dc2a2b42276ee7234d840c3beb6028e04b489c2686d7c54e33848a93c3, 0xc33522c04ac98c5221063666fc14a07557366a87bd05236f9133145cd287c74567597f89620b53a87565db8442c6dd7bd2bf346b602cc13b78), (46810, 0x5821d8598c7a47173cf5d66eb5ee3887976fa325ea03b9931acda3a08e22311104aa8876ac51a4cd1d464dc1694eab367b6e3b601e9da0dabc, 0x6eeaed8f6071dc44e38654359c606100f7d879ade2a33c9a834fcb41f3a1887a0eb114c699055426949405e9b5d76fb241adf5957daa0927b), (40713, 0x230dc1d856439977a474dfce78039955a88c168e0179766849f623cb9ca8a869237aa60631946540ee0678f88694a350e0fbb16c3acaa06c15, 0xb1ce2dc4abf598e7d5a455d54c49575f2300450491c72e0b0a8eee9d35e3de7bb533b9805ded3d59e8729759af63d3a550891b76018c8fff30), (51496, v224, v225)], true, 0xbf56b5f292081531a490458ea41eae59bc6cbc192f5b0ffa94d732de1746429f8bca893c2505e0fb93bf525dd073e72a4eb6cb0f98dc39e3fa⟩, ⟨13896143, 1, v164, v165, [(240, v166, v167), (35653, v168, v169), (57671, v170, v171), (62506, v172, v173), (2895, v174, v175), (835, v176, v177), (8980, v178, v179), (37007, v180, v181), (36276, v182, v183), (34547, v184, v185), (41448, v186, v187), (4287, v188, v189), (20144, v190, v191), (63148, v192, v193), (10469, v194, v195), (29325, v196, v197), (28179, v198, v199), (37681, v200, v201), (54811, v202, v203), (32175, v204, v205), (22968, v206, v207), (57323, v208, v209), (10178, v210, v211), (14888, v212, v213), (850, v214, v215), (26874, v216, v217), (44776, v218, v219), (10077, v220, v221), (60136, 1, 0)], v226, v227, [(1, v164, v165), (8810, 0xddac8eebe3c87e0a0f54245af5639b2e3d18cd18175dd828ab56a1e2e5fb6ff1ad3fa7200d82e52e5e7d4970fdb2362a203c33ee5b6173a43f, 0xc7532524443eab7711fc647a00132c2743b32ce7d6d8309933f749f8a901a9d0f7ae6ad739621a29f3a6f5d8b1d53e2e19f4a5eeca6fb774fa), (28844, 0x4aaa499c9d7d6e7a157f5a326727989387b0343aa4a6ed69beb11312ffaad6b2e3ed762fe0f287a13e75eaa6e4c6558892aa5a78757220d377, 0x2cb710c39c9bdd555fe5162691510f2932d229bf90bb207986ccccf6ff05a6791318e17ecc99b157badb2487dee6403d8796f30134be449750), (64535, 0xcd77c5232fb41131794999cb314b7adec14cd4dfe3150408976fdd708a15b0692b11df592d5de78d982ccfd7cd54861fe14fdcdf715d96c6dc, 0xac2af1e14078e85767f570a58f97851bff1b7ceb5ffbad97def33dbd4328ae314457f7472707fa5a10c320c7aa77e31110b2633d66a414e72a), (30103, 0x2818d88ddad220dab205c4492b5481c17a3e21328eda908bdad4eada31d5a3fb67aac061bb2146dd156d641e9911052cd51e2946cb25c0c776, 0xbdb727377042a5deb06746ca3a22dd203a8810310e7b5d31818be3a81187a723522b260f962b3ef69426c353b8af2d2f2285fcb844f9874eb2), (12555, 0x19e6a2a496f3caa598c841f90223cf0ac25f9ce9a970abc233aaa216340eac6485d227a4f5f9b4e388cce8ba4513f0b7fd0a0cca1549a0ca1e, 0xd9fbc9b257a2adeeb71bd39e0b60418b68256ecc8312d6abfdf49dec6ee8b65a9435af1238a217618fd03f927e006834101a1c92a02385adc9), (13937, 0x5087493dd46226e79c6a4048facffbfd06475b7a378a467e8ff60f2d35a39d9a1cce5dfa802f40fd75761a19f0834166069cd8c8c16029062b, 0x3d07a5ee56953b9dcc39a5d4635cf7e5f8a664aa053afdf616b3de48bda48b9b4dd25a1a75347ae581956bcf688213af75bfc9611ed5ae2155), (41283, 0x98be4898499eb7a223a1d33edce3e98ccc49ce51591fb48507efd1c9a62932415f4f021d8823281e64622c42b238604ae43dae1301cdb7753b, 0x66ca7e143d1d8f01deb40a9c78a35331b5af63658e7772f5845928b26217bf9b14f66b1b56c00a4a6921e0beefa043370a5d93ac8dd71ced1a), (41664, 0x347fdff6d819a0c9f8d6fe6a7a742b3c1da3f795aebecbc08816692d3303a3d6d98d5854d0429ffbeeebb148b3ad0b35b559c56d0ba0831d18, 0x7663c851fd8eec12195f0a94a25422f7d2bd240bfb0093950ec18fd036e1af9831334a2d0283be4569e6ad26d0399c4ab0b426225e51bfb80a), (23235, 0x764d5c0797f6a6ea1cb999736a23d0b89a095ea2867dfdee55e5ba92e42286422104e18aeed38b0d2caa0f19345cca09a27d24a71aae665459, 0x81fdc8775935476887bf49d44ca3d2373b91a6ace0c1a7ba3c5dad7de7cfd3d2a688a8bc7a95462c61e9fd1219e62c90f73d241589d0650795), (58535, 0x5908b8aea2b8f7d96783f7138419e2c9b5531d278a01c2eda5fdbe86b7bc437d904950cae985dab5b4be196d856857c01d7a704693a6fc5fa2, 0xdd83257fd35f716f44f381271f8d63f6eeddc748c5d70733bae59896459c179add72beace462b407aa1c9531d8c4a0f6300acd1b99856e3073), (13694, 0x65989af3f03316499aaf3572528c3693c5ab0c7536cc68f877851d8c4b5267e14e21cef08d5575351a6be8cd00923f895bf7d383b7ddd2ecc2, 0x77eb8460ac871fdcf4b973cc8a440b196aa9c7f2b9cc07074a940a2ce4eeca7df86e99d2ad66eb2f34b7cf5e38eb120850b6187b8cf04d3411), (25228, 0xef19172ac9f9e8b420064b3ff3b1fcb6ad90b073473638a694a8c3440f465f2b55dbe1648aa02b69780df871fbc04208b530667f0274f6a2b5, 0x66db1c8848f09ac50b0176284525bc2bceb63785384c7387c463f50519406b2b80c3e92dcdcc75ebe9e9c4a2d593af950134aeaff9c4372678), (7528, 0x712572fc8557fbddfe1149be51f465e8dacd3198eeea16c4b4b6b4e6a5dc08e49005811709cb69d0f7032ae6162eb2a2ec7be7ce88924ad5f, 0x64d96b80e6da854e04ae8cf175644fc04c85b0ff31803d6900b1a1148c7b688d54bb87f16aa02a51a190421b69a76ebb3789cf2daa3219f2bd), (17223, 0xe519b0e8e579e9280bf1eb93b0db50c82dfecdd1463965691a7f2a23d21f6b25abe048bc119c0fff71d1f64bc4a465efdbe32692593163465, 0xa0b8dc6b6f429417d1589b0281b8c01e0394c44aa174abc4fdb08149a96c7e767e9cbdbd92e3512a5877fe2c9f316155a57b3ea14979e1de72), (33859, 0xd2a61f49be582ee7c494cf3984ffe557118e0791fa9d7fe7380a05d981c1fce23ffa048edb0b0df4c125f4ae2312d1732b6b8aa7cfa9bd8c0e, 0x2f54c2b0b2d54dded3b88958c2b323f8dd38bdf08285df8c72de2a1588ddd931e48f53ba08f3f8e560ad67f6a9b92335ccf0b4e98f6b88d1a9), (46710, 0xc164e424a28e2ea7c5a9ca28f1f9e123917fcd1c5a7601347cd2724f82c61ca72d67fdc62b8accfdc9ed472c4a661686983af8325e255f6e77, 0x7d7c9511c6c609b26848ade27e081eaf79e11ffb320b6b17313919301ed6055e7aab7b9eb95e4f5e67995b90da64da8a3efe3a723f84fcb3bd), (15110, 0x2cccbfad1c78efa53690891c8617b37971bec1a40d4ac5d6a7e2e00bb2dbd5e9fc2c24300bfdbd3dd8dfaa8f5e2a0c276f9cc68d7923ec6db5, 0x7e36710fcd0ba3558239c41a5651b1fdad592438f238a1b0db2650d371ef2f8fdb80f21e7cbeb37ef93d250478e636c682746a259c05a9f6a7), (43548, 0xcd413fbedd1334f727b0c17ff55fb1a78f408f8ec8838e7d7d6a04b7b896ec8ad3998a56210beb9047421d67e05c63d9cf2ceaf27e5022ddde, 0x8f3154a5683e8d2357a66d8918b4ecb95f21a0b6dce37174150707498d64ad9fdff0577d2d71efadf4d31d2823a410f4fb7e6cdb6a5f12bba2), (43566, 0x14f2c3ab15c0019234ddf79a580f9967ec358ffe041db9886cddfc33581bf3a88956702580d85136e5b358c6189f1f4d01120eafd91518159e, 0x343d1b71f45bbc07d0799e7918e80bb090baa3a01baec62cda74648ae4366cccf6546c62ee5b0b05413674020ad71ef238e632aa58637c2eca), (34037, 0x135adf6215de01c1df56853cc6677e0d2a83b90f59273f2ea407d2fb1a27d4ecb4892988a4f28a01e7c11dd6ca1ca2dc033a982d88890401ca, 0x224e054114735633cff4df5cc1d0ac89242c9f6de55b2033bdf8649574b2093ca6399a90188aad9486a130a073b9f5a296d857fcf5147ca276), (42885, 0x398838f4c959c3012d69303592afb5cce3dbd244e7fde7a71aee9583ba2998874f21d748695746deb9a8bfd1090a76cff6407e531cd38b72ff, 0x8cc6c0f45faebf365cc058c7b2ef0a914c84b2ad12cb7adf33a002b7a2d3ba2135e60618fba99b852dc4eb936f96a6b206591f7fd8cf08c432), (20097, 0x76611635eb079d087e92186a6603b30664cc7f471cd859b359167b8f557113defa0cc0de815e7491eeeb65c1b70d8ca3f5c8b89b50e40266d, 0x2f55d0f81d479d6dbaed86a3fb7d4471b32c04c166e44b030761ae439edf17dd7180d25adfca995bf0e47ba9563e9efec5a3e142639790a1d5), (30046, 0x83e391374f74408b26d9bdbdcf80989ffa563f93cec0e8eee3ee15f8b3b0f353b0b7ea11394be5403a8ba4fea67cb78269f0903506f6d245f9, 0xc3c68daf968a6d6741528c1772cb7e989bf1fa7c9d09e48a0a614e56802f97782f2d38bd0127eea9606c492b977942a9ab607a200505509b6c), (40119, 0x60b92cf1207b8e92d8a56715353cd89aef773de9372e5e75126b59b5248f26c838c69f8708168582412e9d95474242fdf365b1b53ab8215e3b, 0x8d9f4133221f9c5a92b8cc5da39701cc59a07e1bb397258341b395c8af034bad606959c66dec638eac8b62e645c2cc8e5109a72f7b4f6b14d6), (60349, 0x509e04e38d1c27c1c20721cb34cbb05bf15a8f4daf2f98e32471ca6b26a60ee9f1b6316b86636dc8296566cbf6ea14d818a1acccb3a591ebc9, 0x1df8a6840c091cc5873b13e8893a367a7fb03d633029b3dea922c571c2eb0ed924f64bcab60304657c49a55e1d5c62610983abdd314aa4e308), (36292, 0xded714d6a56ed9540f57e1cca33c63f07a6925e21e674e9f5a9d98fdfdff441022861dda39c0671f4fcd786282f257c2aa26b7cfcae1a685a4, 0x4bd8543950eeba8c3c7159a5dc9052cdf1e807c5dacccdcc95e3947d1a7a66a26e5bc28df73bcfd0ab8fc158cd058c3f7784417d1f71dc4bb1), (26776, v226, v227)], true, 0x4964887a1683b8d1879ca45037a0ea6765c916a6632e9533b31b99ba90e264d7c4d483f7d19b20115505d43854c1f84984aa73820b8dbab8b6⟩, ⟨208125523, 1, v164, v165, [(240, v166, v167), (35653, v168, v169), (57671, v170, v171), (62506, v172, v173), (2895, v174, v175), (835, v176, v177), (8980, v178, v179), (37007, v180, v181), (36276, v182, v183), (34547, v184, v185), (41448, v186, v187), (4287, v188, v189), (20144, v190, v191), (63148, v192, v193), (10469, v194, v195), (29325, v196, v197), (28179, v198, v199), (37681, v200, v201), (54811, v202, v203), (32175, v204, v205), (22968, v206, v207), (57323, v208, v209), (10178, v210, v211), (14888, v212, v213), (850, v214, v215), (26874, v216, v217), (44776, v218, v219), (10077, v220, v221), (60136, 1, 0)], v228, v229, [(4963, 0x1d288f9175389d2d852760a83897a2025cbbc843ad0a2f46407cb8b86276fc9e5e1e19957c69e077e631ff14d95269c4c32793743704d71e44, 0x6f8c6db33d0a021be51b78a8184b8b2881b246d150e0181dd626ad0f96f8a5ea5c65566f82e0adf9966fb4a0105d8b041c01a7a0d78652abf0), (63541, 0x534a44e3b484d66ffc7f41a81bfd4ce39ae5de6d6172aa33ac89c0be892fcf1f7f0deafa55c7791f17af4fdf2899187c72267337e4ccb97e63, 0x24806a8887a59fe09791edb063faf956e4e03db4b5a147c753d1109c27311bb34306794244892fccadaddfb0914afc47e1962ee1cfda443248), (65131, 0x3801549ca0a857e8fa2990729c402a6d20572809f3747c7c6a43553fe4e1bd51fd35b7dd5d64b1e9b12e5ff51e5e75cab0b41c604791787763, 0x959790abd3c663deadee5b942bf5863eb5281b56c9b46493188ab7be642600ce4d3bb4fe874e31b7381e1af1d7c279c02b8d41c6d30a8f336), (35827, 0xfb62a178f68ab816236c488a0295e85ed0cc9c40b1f3df8e685176cbd96e49143f58a2262bda8ddede64aa7ae24410029511b50f4ed2ca231, 0x72942a3a27480f43e8957b520154b765c83f679fd314d986ce51f08cb07e5dffa5c555f6c10dc09455d0fd3e8718ccb1c3b1e3014d0e9eac10), (51782, 0xbecf7134cef87c1926b83acf16d23ff437cdb6999c42ae0b7f50d6960635f2327d2c90cfa0cc7c52889e2ed172cd4dfd9c80b675287c3725ab, 0xea1004da5594f0a419c0cbb98887413939efb9382b21198e4deeba03ada294616c27f8bf388566f72590e7590ee88c01d566ec9f29cc7118f9), (47187, 0xe7e76fbae7f3417c1efa45aaa6137453ebf7d75bcf18cf5f097e7f4af3f50801663f164d9d03ba87122ac43b362858c2acf64cc2aad431c96, 0x3c909df7be0475c7a5ac1661b5e04d76d80a918bca5c013b5660f9daa9aaecd46a3de4a09c7025c7fbd81ce0938219e963895b1812281511ab), (20888, 0x2fe7e015abaf3ac4a1bca5326a0ad9168bd642075bde93971bb4a376d2825c538044f409a0414d49c13aa9d62bc5000b5572313a362a16cce3, 0x965f48e9fd578254b7b233f2a28f8c69133eda82e11242056112b0883ee78e9d9c294e8ecbd75520471554f7efaecf1dfec85b5fbd83bece2), (14967, 0x12b9f820a2d9ef80786a8655a5442f26a0a76755e6a60dfb450ab39d04759f185a8142d4457b5cf26f8c1ade8d8848f3242fc383eb09d88ae5, 0x8977121a5190cd7b32fdfed5b9dd5f84dda5a5f8c3a3756c148e6f102a60f4a262ccd97458c8e0f84c6782ba4f0d7963dbb549fe92fedc5fe5), (21549, 0x8fd6b1aef0280ef13eac75e2ab7b176fa19a173460934e08ed20cdbda65bd814b3d4718649276725f179838c3957bae7713066c1a3da165b90, 0xe510eab5688f0a8251a86862c6b4bcd2da3456006635e6579cb83ee7df13f16fda64ccf7ed32604a26a628200abd903ed62b32e913c9418274), (40590, 0xe5150b2ab61edee80e2ea9912d5a961a6c7b3bec760e93f5401607f1585e7ce152be40b57a773017b0b8ad0b3ba4441c5c642c6aff71a9e6bf, 0xea30c2698f3013b1ff027f8f0bb69b1e64b35b8479ea34a7c65ca0a1089daaf739de9886fa7b111a9bec89edfc0005c4309b83f52fb2a2fc7b), (43878, 0x98edece67e9ae764275fc7b87cc7bec7eceba732427f0f6fac6ff5257f44028a1be6b0e576104306966a11fecbba0bcfd05935cda6bec00d0b, 0x90e81aeef44e5bcb4d2e48b719830005b66e02f90834ffafb1914bfbac40b84099010c4607079b707026c559866013dcdac338bc362fd5e11f), (38260, 0x138d5cb52eaa1cf6ad85a7f5ae2ed61fbe2529bb4a931ef824284d6fcf80037c898e80e33031732d1f43eb0373ed05ff6d52ba07d7afe45517, 0x216900910e5b49cd96ea3ee908808cde3e04156eac55422fe0ee8606f65be94dbe16dea3e44631ec42558e21347ae6fdf9dc99e53d8b51246c), (41405, 0xae10a960d69ed419cf13ff388a9caecb54d220fae0b8a4b7c7f0d53ff8510efc61899f6ff1e6e145a6c40fede67830813d9e6d3c78959ee8b, 0x157e4e87ba357b74da55c82f279e89c5599c42e4958ed8230ef8221d053cf534d27b7e36a965557b655789006454c8d949a1367dc92d67f2cb), (14661, 0x46d485d36b2beee7d522445d1be7d330117f839e9b258dc3654adafcfadd1cc39a1b64224738aa0c74a22468132940110637fce8eb434dfcd7, 0x3cef9c98d5293a3da79c3aec2a943eeb99ea0fad2bf7670592737ec3a4e1cf28a94d7e2dbea5fb97d08a32242f2d2f41f71a2c608e01a436c0), (6761, 0xaab01757b11e8aae0c86b2eed0bf992db582731e0c938ae41eaee99e36fbc1468200df367edef7a4e3ba0ce99d3ace5884a7d7f565b7a290a2, 0x9c3a1da3c92c31843fcda6fbb1fd937d808422de6e9f372fceb7e896f72478003a24b34bfcbe454f89bc153d8d8ec6394c3b280d1194774871), (59699, 0xbb031479f5315f3e38ff33bc96a18de2023bd2cabdcc29446e7874022256ede88cac1ce164970917da53f9ff96fa0d4dfc35d4b20e9cbc22ce, 0x1623b5b8bb0727cb5456afc59e623d3cee05460ec3d92accb6f0a364d08be944ed1710617be33fcc46fb20dbf6306347b79ee6b65105f2631e), (58857, 0x7b5850da4dc7ece9ad84073a71b013a4b1ca51cb887dc3a75bf1ef80ec71aa5aeaa63b0c70967d6c208849763ac1d4cfa907c1b5257e909a89, 0x12f745c020d2abe6967b51bf7f6847293ae656555e8ec3c3c523c222b2dea6d099b431996bda2f54ed36db93bcea9ed4862d8dfd14d565a63a), (31622, 0xba8136bd7b5eef79119f71fbe1c1fbd845b6ce8d9421e454879d449072cb8d3c1bfe3dfe4cb86cc096b7bfb7fa79a31d51ec139a6480120b71, 0xb57da2360537be5dfbe330b200e8e71a7060ca389a6b4775afa78122daad2f723ee171e5e91185856e91679f3dc14dadd3e084d8ff702e002b), (36010, 0xe810cada123dfd6eefa9ce0b389a695e9206d2e828dd9375ff7b0d272419df591ff536c0bbf15064b062de3023eb656b51eb7e41d9edb2490d, 0x79fe067231ce704a07b3d87b3dcfcee66c28a5018a8c7b378b28af24ed8529b72decec265c565d9ce92acfc7716ca58ada1990188eff22ecc5), (22526, 0x1b57d9d34aa05a6eb3aae11c1e0b317340ea50d69b6d8568fef47955d3797d6fea26a41f55a011a459e3f1e225dfe640bcce215cc8631e65d3, 0x8735419caf933c44e9578ece4e1e0417187c8d5d4b4c042e31923d514361c456ba0e3d68b51d0a21fead3efba8fa3df752cd096ad64b481341), (10521, 0x9ba17b8003356b93f8adfc4e3e0ddc90b2114198ae2de7abaa0253d304758d37f3ed8b839df4e00771f77734dd8b021da10b8f0c140e2b3277, 0x33f0ff4802917a8b2c8ba8e3d444b68f699e31379de2fbc726eba9c36591a2a85aa7b9f58ce6332a32f0fead5c1b3a7efa88897d5a9b6919d6), (5040, 0xc7476a799764cb0636e3eea02ccbcde021a7a4b96ce4d4e1d05894550c9b4a6999209ae0978507b6315671cf07afafb06c6e58b8c0da3f900f, 0x94dccf65bb3ec28443f360d2eac10b96c1d42b9b5537b854a9e9fb37e0c9bd7769964ff10ec9afce1a54b188a62d7210fca7b01dc07a47e11b), (64472, 0x8f48ad1ac3a8afbd2165089fedd86b777b3e9613a50d15d61bc19e7c4e57f826b1438450fc01f95bdd25417acebe6ca29ed2afad838c960fb6, 0x6eaaa5c869b659b438c3c8d546b5a046a280064af01ad7caff91f6521eff635e23a2a677c262785cdef9b2bb5a1169fd394ea9b1b0e187c268), (47299, 0xba398a729bce21dc522e171f680607d5f3b24a389934f428358089be6b61d6504524652e271faa68f79fc70a9589fe8553c110c90c3acecb21, 0x259c0046b5bc04893373414c345d13398ae1550c094a500c98431ac4933820532780538c7b1721773f065bfe96a9761ef4cab2b79201de9a50), (44755, 0xd396d9c920f75d9a2eff5d5c0c4e4b672d44db911c8678bccb66680f970eda49f995fb0669863905d819bf217b2535ea4aa73e989fe44cd715, 0xe32841efc790b129dfa5e2ad7c48b97dd29c5b4a500b64821baaa4887aeaaa1122a2826737a8bca2756d1862a7d8902d8824681fb5b7167150), (57521, 0x32015d6f8cee768596f0d7d0644c3507b825dc9c2db06676f538f45b0f534479ce39d366f6cc890df234641341feaaa665e2b139da3ad23fad, 0x78ffcd45b40b76107110d0777d8a0259c9194550d239f14414f96d3457d3adc39af7156d63f2cb00f4b803ca271799c1c73ad9627f9e97549e), (64632, v228, v229)], true, 0x36b4db2b638b94cc0ba6218790e7d603b5a2f5c24784be8ba3aa9a8831e08f10a655b77ca96e078869f42c14fd8f31a90dd08b465f23659a23⟩, ⟨541203384023, 1, v164, v165, [(240, v166, v167), (35653, v168, v169), (57671, v170, v171), (62506, v172, v173), (2895, v174, v175), (835, v176, v177), (8980, v178, v179), (37007, v180, v181), (36276, v182, v183), (34547, v184, v185), (41448, v186, v187), (4287, v188, v189), (20144, v190, v191), (63148, v192, v193), (10469, v194, v195), (29325, v196, v197), (28179, v198, v199), (37681, v200, v201), (54811, v202, v203), (32175, v204, v205), (22968, v206, v207), (57323, v208, v209), (10178, v210, v211), (14888, v212, v213), (850, v214, v215), (26874, v216, v217), (44776, v218, v219), (10077, v220, v221), (60136, 1, 0)], v230, v231, [(1, v164, v165), (59568, 0x6a8f473e55dfb9f7725732317551735476a7c3fc47788fccb70faf44c1b18a2bc92dfd5ed15585053fbc02decce13e7213a16af3d827e93cb, 0xb3ddf368159abf62057f1cad7d15608d06dba5d58f25e2f3d6f5cc5ef3a4b105884a288407eab4a6127146f2dcafdff638a33c2b9c0f30d776), (50677, 0x9eacdd17cd92c147ab3b8d246be91e6ff7f323428d34c05f21fe96aacc03091993923995d3a841962cfb2f2a8e45efcd7b93a9a98dca0fc1c9, 0xbbc5e6bfa207ca3a3fc5890a49450a21216294ed955e3bd3150b33f51a2447f7989e685dfcb27906696c533bb0d1d06f944c5c8a8cf5c6a984), (64950, 0xe29f428e008775b80ed390bbe989b3fdd11eb6c1c6104668263f81f685dac6b5a797ba53576a2e26ce187fc2eab85c88d5d9344e7a7670b4f0, 0x560b7efdc2f5a03fa8d37fc2a396e55c1829fef85b22f8e4a6be46f5af64adc392338982569b62699b5494f5b68b68928c878b3aca8ea5f5cb), (47660, 0x41947c04c60eb59bdd916d7c63e521093842d95c2d51971de027e5e7e0d090434ade5e53a699f237f310225fb43de283c3f50455025a707acd, 0xe2b35e920fc7fb3f84c2ca047a91500d4920580f4509d162ba89cede987b8a02802b3f25935ef746e4db38ce2373f6d03b2b3cb10f74551b29), (53564, 0x9d9cf8ba2011a4400c33c304c7fd1a7e62678718d088426b93a92734e13f3f4d0ce3fb3e9d49598c0211466217258eda8e8d923d984f7bf12c, 0xba9f981f5d7513a826dce75cdf233340a75d86adadd3e457cc97556b1e37e1de1af177fc9cb12ba15f965888d63899cea7488c50333e82d7fd), (29653, 0x746931e16f03349c48fcaca03af2debb5a321842a3f10f53f9c18ca28277dcee7b07eaa7959e464b17c58c8dae3b64c3d9fb2eece8de1e68f3, 0x370f155954025af0898b08515e047d3eaee3cdd2dbf60dcde730011c3cbdc3c1ac96ed651e42ab32131cada00d0f744bb7246a59fe61ace022), (42385, 0xaccb6b5c5ed94751881499128dfad93f8f3dd1aa2b798e09b89772f9c9dd7c81ef92824e0a8d06d00ec8f8055e4018de2b0d555be6729f3abc, 0x3b1ee889e50861e5069dfceac2ba18556bbb0435c3f80dcb1baa9bd4d470518f6ffda32c87dcd2845ed2c4e782d78ead2af1e0173ee223487a), (50924, 0x3e1a2f91f5d9fe98f6260e56a01aa1904379be5f5c308273c1976627d1af5324ae6a0154e5dc4541beb81b568a3603806396d5264d16b07933, 0x9b8b04551fd17cf58ee5453477df95f11ca7abf03cb3bb504d732d81e0a03d452e861448b429c778c723a72f8dd5693ef6561817298c435ed7), (16719, 0x8f646768f1937f5f72a601ce47eb0d9eba0f80dbf5caef57a98440caa6cc07b8abc17e56c14bcc8ef7d4bc1f66f003c3ffb964767fc320ba6b, 0x476c334cddef690f4ad60daa1df04c544e6d11d115f0d5d8716ef934436459add98ea639122d315977d634bce460df04ccb76f84a55853a912), (48391, 0x2974488e6c52354fdd383a7e1f22af107ff027f738a81aa5b2ab5ea61e0f08437f585b72d653e40ed3cb993c426228d6b336f2285b4c8ad728, 0xb025e3f2a91cba5a268f53946b3b1500cbe62036ddf7f52e66bf5bc091a62e50ca6360518161218b5b36874cdbabcce385e0e22fc37f276df), (2627, 0x7a87b4981bedb5e06599ee3312376f77c2d0097ee61201554078cc9c8daefef023191175d04f333b0deae8665713c85633fa2b0e5e0cf569b6, 0x3492a76106fe9940b7e1580dc4b75b125ef9d19333deccab91c386e2b2f8bf1ad2bc1f2987e8d7465c7f9597ea3b8e08f959e385cdb16165bf), (51333, 0x2460d004632990539036429c1d2635e13fbac6aee8c7b36da830d40c4bf034cc222017b1932d5bd644d64dfcc22e14b17acd344b5eb755f7b0, 0x3a560cea3bcd8395bd974120360873ff56863a2a5764f9f47216d78120de134c9cf6199287f4c2896fd91c61fd041daaea9cecf3c7afc2e37d), (7683, 0xd58e20e42c42cf6bbe7e1a7751090a6ecaf63f1cadddf342f288604c47d6ff4dcf8273ba9d7445193b9e19c1a914eb1620cd924b136fea5781, 0xd1dc3d6e5495a590fe6103921babc7777a9ea04c526fcb125ad87a67076f343440a8f40297fe529ece3388363f17055ee11189260320fd932f), (674, 0x901cc246688db08891d1ee921c107cddc158df5732c43fd71c2ceb5aeefc714581744fceea4f9d3104328e6f11e45baa3e44e4aaeec43037fe, 0xa13a7f33204b58188d8902bb5ed98e9df76dde9ea8f6d5d30d633643a1adcc1067ee731c24fbcd1da4e428e9b23ce32ad055509e7c84577617), (57489, 0x62b8e83761ed05f6781e56a8c2ea0434a71596034ff4c066dbf1d283e12f4fbe0e1273357cb625797ebced3c6d8829ba4e29ad39bfe8a5cd4, 0x5a9d10af2152d131f38f99cda61ec23879933f1dfeb32f317b4b2fa046b544f8648554d8d30cd32ae93a31564b37b41e21dfa07827be6951f0), (995, 0xbda4a8c1c282dd373f077cc99c5a03f4ec34a0a22ba54ae8ec7dc6520b0d8843644dbb9e60ec715d0089a6b092b81636ea77c602b5cc44aa97, 0x34056a4b45c847993d8c198cc79e5531e7bc46625ff676df0bc66ad66bfc8449b646a8c271c0b539fd373dc3e0afe9e36cd35930770869cd57), (18014, 0x5146ab769295cf73e8ffdcdfb358655bbff37e20dfcd2516075e8ceeb5d81c28a8d6d3f0b3caca04e14973b7b870f3b7a5c302b3c12521a252, 0x3312a11b201adeda34f67ae02cf6673f00326face1b558856bed56c87511e908c59e716510a2d70e38d8b10acc7d2a4a8bb964d4dd49352afa), (34429, 0xac2df02fbeef1f8d607e0d56f9836931c67b7be5f8d81c4f72209426a65daeac58d3c1c22b92f30733d0d889365b4485ea6bab32663726c8e6, 0x237fe370de4a5218b2d03209aa0f25afa558b4b3bad3331f8c2e1d3ee8518fd1a12d2b79ef6a0f4d10b01f5cff428cd1cc2739689079c1d224), (34870, 0x1a040812cba04fbfd781435d7d4de69d6d41d96e085a919d3577eb116012b235de186cea474c09d39a5d23214e585fa5cc12db100e0bf3eab, 0xb6b734762fb8addb908c7ed2426dc53b69886721dc3dcbd17750de9fd2c7bcdf3c839008204f5eb4d05549bb3928cc8c71a0703c3edd84ced5), (61229, 0x5903f4c8423e42a43b038eb52f941f35183b5bcfe7e657fe0d6fe29c4dfc01fdae5aeec081883f3b788777c57f0deca5728f045e79f340a91a, 0x17f678333a2e4f72749e78500b21e8a4c6c4a015ee24057e3a8613c0e9e3bc121c10b51c0b500fac92226eac06fd132b3a0c89acda4b99f297), (20827, 0xe5618e4209887319b12d27f9a187c0918a2b1e8742e76cf0fc4962b03744bfa37e1b3a3738c72993ec8fe7f9ecfe7973fa31f0ceb77865c716, 0xe9472dfeb902e0eb5c37c72d983f1cfb8e8a296f1a0533fffd7cdda531da3a65cadf5c52060e4c6bc4d5dd9c5aad534a84e5a7df7e84cae483), (44786, 0x6cb53104641233909fa85a66d19b32de4d1ead589676874d03990713b2dd628cd3c8649c5e3ea6f19b76c631bdb7f5d026f64486612d661f37, 0xb3fcf171642959af5d8ef126e925e84ffef1630638947cb038218e28279f1670f6c97da93190805bae32a6b197b3fd68a5c52556bd1875d214), (64978, 0x804be4fb93dc91a67b3ab90a95e1e7f9f47cfeb3ef7c61abd996a7d02a26594af82815f4f4d471d9c8935d934a8b9d29a101d5a23454e8df2b, 0xf035687b4279a9fdb0c5e9bc064ea7d25fbb6c00642ccde3c35f29bdc338807dc7637d8526285695091c67d1c0619cadb602c703687f58396a), (3385, 0x3ed57ad8c5c490dc2ffa4396388e5966ad2c66a22be6fd1236c997714470b6d416cb4fb6cad190923327deeef2983dcca66162a039b35ef61d, 0x3bb4ee79355043339fcbe879e9f3571764deedce6be640184732a4e65111ec1bc18d93f5ba57fec19f61bc3c5a9331b74d463b164cdd8cbf2a), (60465, 0x71fa00eb1fa37c334293b475fdab8ff06cc90a4aa7ecfe523a5c889df04108511df15874835b5f2d52fd6f2473a8bbaa55f838413deb2db7a2, 0xbbb52cdd42e310481c17c4d085bc5ea2471861ec6b5bbca398b758430cc973b55218733da091c55e9c35ad8d2781a5c63edca2ed5abb389502), (55128, v230, v231)], true, 0x17e48b929125f482a0c406092804cda2f796f03343f2b463d2e3865954c329214d66a6e2843efc7e03b2ca51dff29bf649661438684f23cde4⟩] rfl (acP pr_0 (acP pr_14 (acP pr_61 (acP pr_133 (acP pr_146 (aoP pr_176)))))) rfl
    (Or.inr ⟨ltB rfl, rfl, rfl, (Or.inr (ne_of_nbeq_false rfl))⟩)

-- ### 7. Witnesses for `2 ≤ n ≤ 100`

abbrev wiP (n : ℕ) : Prop :=
  ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic n b (b - 1 : ℕ))

lemma case_2 : wiP 2 :=
  @wcP 2 2 3 (by decide) (by decide) [(1, 1), (2, 3)] rfl rfl pr_1
lemma case_3 : wiP 3 :=
  @wcP 3 2 7 (by decide) (by decide) [(1, 1), (3, 7)] rfl rfl pr_3
lemma case_4 : wiP 4 :=
  @wcP 4 2 5 (by decide) (by decide) [(1, 1), (2, 3), (4, 5)] rfl rfl pr_2
lemma case_5 : wiP 5 :=
  @wcP 5 2 31 (by decide) (by decide) [(1, 1), (5, 31)] rfl rfl pr_10
lemma case_6 : wiP 6 :=
  @wcP 6 2 3 (by decide) (by decide) [(1, 1), (2, 3), (3, 7), (6, 3)] rfl rfl pr_1
lemma case_7 : wiP 7 :=
  @wcP 7 2 127 (by decide) (by decide) [(1, 1), (7, 127)] rfl rfl pr_26
lemma case_8 : wiP 8 :=
  @wcP 8 2 17 (by decide) (by decide) [(1, 1), (2, 3), (4, 5), (8, 17)] rfl rfl pr_6
lemma case_9 : wiP 9 :=
  @wcP 9 2 73 (by decide) (by decide) [(1, 1), (3, 7), (9, 73)] rfl rfl pr_19
lemma case_10 : wiP 10 :=
  @wcP 10 2 11 (by decide) (by decide) [(1, 1), (2, 3), (5, 31), (10, 11)] rfl rfl pr_4
lemma case_11 : wiP 11 :=
  @wcP 11 6 313968931 (by decide) (by decide) [(1, 1), (11, 313968931)] rfl rfl pr_150
lemma case_12 : wiP 12 :=
  @wcP 12 2 13 (by decide) (by decide) [(1, 1), (2, 3), (3, 7), (4, 5), (6, 3), (12, 13)] rfl rfl pr_5
lemma case_13 : wiP 13 :=
  @wcP 13 2 8191 (by decide) (by decide) [(1, 1), (13, 8191)] rfl rfl pr_74
lemma case_14 : wiP 14 :=
  @wcP 14 2 43 (by decide) (by decide) [(1, 1), (2, 3), (7, 127), (14, 43)] rfl rfl pr_13
lemma case_15 : wiP 15 :=
  @wcP 15 2 151 (by decide) (by decide) [(1, 1), (3, 7), (5, 31), (15, 151)] rfl rfl pr_29
lemma case_16 : wiP 16 :=
  @wcP 16 2 257 (by decide) (by decide) [(1, 1), (2, 3), (4, 5), (8, 17), (16, 257)] rfl rfl pr_34
lemma case_17 : wiP 17 :=
  @wcP 17 2 131071 (by decide) (by decide) [(1, 1), (17, 131071)] rfl rfl pr_96
lemma case_18 : wiP 18 :=
  @wcP 18 3 577 (by decide) (by decide) [(1, 1), (2, 5), (3, 19), (6, 7), (9, 1009), (18, 577)] rfl rfl pr_43
lemma case_19 : wiP 19 :=
  @wcP 19 2 524287 (by decide) (by decide) [(1, 1), (19, 524287)] rfl rfl pr_109
lemma case_20 : wiP 20 :=
  @wcP 20 3 4621 (by decide) (by decide) [(1, 1), (2, 5), (4, 13), (5, 211), (10, 55), (20, 4621)] rfl rfl pr_69
lemma case_21 : wiP 21 :=
  @wcP 21 4 8352709 (by decide) (by decide) [(1, 1), (3, 37), (7, 14197), (21, 8352709)] rfl rfl pr_128
lemma case_22 : wiP 22 :=
  @wcP 22 2 683 (by decide) (by decide) [(1, 1), (2, 3), (11, 2047), (22, 683)] rfl rfl pr_44
lemma case_23 : wiP 23 :=
  @wcP 23 6 v5 (by decide) (by decide) [(1, 1), (23, v5)] rfl rfl pr_201
lemma case_24 : wiP 24 :=
  @wcP 24 2 241 (by decide) (by decide) [(1, 1), (2, 3), (3, 7), (4, 5), (6, 3), (8, 17), (12, 13), (24, 241)] rfl rfl pr_33
lemma case_25 : wiP 25 :=
  @wcP 25 4 1440528320401 (by decide) (by decide) [(1, 1), (5, 781), (25, 1440528320401)] rfl rfl pr_179
lemma case_26 : wiP 26 :=
  @wcP 26 2 2731 (by decide) (by decide) [(1, 1), (2, 3), (13, 8191), (26, 2731)] rfl rfl pr_63
lemma case_27 : wiP 27 :=
  @wcP 27 2 262657 (by decide) (by decide) [(1, 1), (3, 7), (9, 73), (27, 262657)] rfl rfl pr_105
lemma case_28 : wiP 28 :=
  @wcP 28 3 369181 (by decide) (by decide) [(1, 1), (2, 5), (4, 13), (7, 2059), (14, 463), (28, 369181)] rfl rfl pr_107
lemma case_29 : wiP 29 :=
  @wcP 29 3 68629840493971 (by decide) (by decide) [(1, 1), (29, 68629840493971)] rfl rfl pr_189
lemma case_30 : wiP 30 :=
  @wcP 30 2 331 (by decide) (by decide) [(1, 1), (2, 3), (3, 7), (5, 31), (6, 3), (10, 11), (15, 151), (30, 331)] rfl rfl pr_38
lemma case_31 : wiP 31 :=
  @wcP 31 2 v0 (by decide) (by decide) [(1, 1), (31, v0)] rfl rfl pr_156
lemma case_32 : wiP 32 :=
  @wcP 32 2 65537 (by decide) (by decide) [(1, 1), (2, 3), (4, 5), (8, 17), (16, 257), (32, 65537)] rfl rfl pr_91
lemma case_33 : wiP 33 :=
  @wcP 33 2 599479 (by decide) (by decide) [(1, 1), (3, 7), (11, 2047), (33, 599479)] rfl rfl pr_110
lemma case_34 : wiP 34 :=
  @wcP 34 2 43691 (by decide) (by decide) [(1, 1), (2, 3), (17, 131071), (34, 43691)] rfl rfl pr_85
lemma case_35 : wiP 35 :=
  @wcP 35 4 0x60d5d85bb3b5 (by decide) (by decide) [(1, 1), (5, 781), (7, 14197), (35, 0x60d5d85bb3b5)] rfl rfl pr_190
lemma case_36 : wiP 36 :=
  @wcP 36 5 196917841 (by decide) (by decide) [(1, 1), (2, 9), (3, 61), (4, 41), (6, 21), (9, 27721), (12, 481), (18, 11721), (36, 196917841)] rfl rfl pr_145
lemma case_37 : wiP 37 :=
  @wcP 37 40 v81 (by decide) (by decide) [(1, 1), (37, v81)] rfl rfl pr_241
lemma case_38 : wiP 38 :=
  @wcP 38 2 174763 (by decide) (by decide) [(1, 1), (2, 3), (19, 524287), (38, 174763)] rfl rfl pr_100
lemma case_39 : wiP 39 :=
  @wcP 39 3 134473349011 (by decide) (by decide) [(1, 1), (3, 19), (13, 1586131), (39, 134473349011)] rfl rfl pr_170
lemma case_40 : wiP 40 :=
  @wcP 40 2 61681 (by decide) (by decide) [(1, 1), (2, 3), (4, 5), (5, 31), (8, 17), (10, 11), (20, 205), (40, 61681)] rfl rfl pr_89
lemma case_41 : wiP 41 :=
  @wcP 41 7 v27 (by decide) (by decide) [(1, 1), (41, v27)] rfl rfl pr_223
lemma case_42 : wiP 42 :=
  @wcP 42 2 5419 (by decide) (by decide) [(1, 1), (2, 3), (3, 7), (6, 3), (7, 127), (14, 43), (21, 2359), (42, 5419)] rfl rfl pr_71
lemma case_43 : wiP 43 :=
  @wcP 43 5 v23 (by decide) (by decide) [(1, 1), (43, v23)] rfl rfl pr_219
lemma case_44 : wiP 44 :=
  @wcP 44 3 2414250301 (by decide) (by decide) [(1, 1), (2, 5), (4, 13), (11, 175099), (22, 35839), (44, 2414250301)] rfl rfl pr_157
lemma case_45 : wiP 45 :=
  @wcP 45 3 204521695561 (by decide) (by decide) [(1, 1), (3, 19), (5, 211), (9, 1009), (15, 3571), (45, 204521695561)] rfl rfl pr_173
lemma case_46 : wiP 46 :=
  @wcP 46 2 2796203 (by decide) (by decide) [(1, 1), (2, 3), (23, 8388607), (46, 2796203)] rfl rfl pr_125
lemma case_47 : wiP 47 :=
  @wcP 47 13 v77 (by decide) (by decide) [(1, 1), (47, v77)] rfl rfl pr_237
lemma case_48 : wiP 48 :=
  @wcP 48 3 41432641 (by decide) (by decide) [(1, 1), (2, 5), (3, 19), (4, 13), (6, 7), (8, 97), (12, 61), (16, 6817), (24, 5521), (48, 41432641)] rfl rfl pr_140
lemma case_49 : wiP 49 :=
  @wcP 49 2 v1 (by decide) (by decide) [(1, 1), (7, 127), (49, v1)] rfl rfl pr_183
lemma case_50 : wiP 50 :=
  @wcP 50 14 v13 (by decide) (by decide) [(1, 1), (2, 27), (5, 166531), (10, 33671), (25, 0x303f3811eba3fb23a431), (50, v13)] rfl rfl pr_209
lemma case_51 : wiP 51 :=
  @wcP 51 4 v7 (by decide) (by decide) [(1, 1), (3, 37), (17, 17050729021), (51, v7)] rfl rfl pr_203
lemma case_52 : wiP 52 :=
  @wcP 52 22 v25 (by decide) (by decide) [(1, 1), (2, 43), (4, 925), (13, 0x1c7f270ac47549b), (26, 0x2420fa64e0eaaf), (52, v25)] rfl rfl pr_221
lemma case_53 : wiP 53 :=
  @wcP 53 3 v16 (by decide) (by decide) [(1, 1), (53, v16)] rfl rfl pr_212
lemma case_54 : wiP 54 :=
  @wcP 54 3 377604937 (by decide) (by decide) [(1, 1), (2, 5), (3, 19), (6, 7), (9, 1009), (18, 577), (27, 397760329), (54, 377604937)] rfl rfl pr_151
lemma case_55 : wiP 55 :=
  @wcP 55 13 v35 (by decide) (by decide) [(1, 1), (5, 122461), (11, 0xf446556b35), (55, v35)] rfl rfl pr_231
lemma case_56 : wiP 56 :=
  @wcP 56 2 15790321 (by decide) (by decide) [(1, 1), (2, 3), (4, 5), (7, 127), (8, 17), (14, 43), (28, 3277), (56, 15790321)] rfl rfl pr_134
lemma case_57 : wiP 57 :=
  @wcP 57 34 v78 (by decide) (by decide) [(1, 1), (3, 3367), (19, 0xaf52c8652c10518f1560d19f), (57, v78)] rfl rfl pr_238
lemma case_58 : wiP 58 :=
  @wcP 58 5 v10 (by decide) (by decide) [(1, 1), (2, 9), (29, 0xa14f07d736b90be55), (58, v10)] rfl rfl pr_206
lemma case_59 : wiP 59 :=
  @wcP 59 3 v22 (by decide) (by decide) [(1, 1), (59, v22)] rfl rfl pr_218
lemma case_60 : wiP 60 :=
  @wcP 60 5 179265994321 (by decide) (by decide) [(1, 1), (2, 9), (3, 61), (4, 41), (5, 2101), (6, 21), (10, 461), (12, 481), (15, 229741), (20, 263761), (30, 362581), (60, 179265994321)] rfl rfl pr_172
lemma case_61 : wiP 61 :=
  @wcP 61 2 v6 (by decide) (by decide) [(1, 1), (61, v6)] rfl rfl pr_202
lemma case_62 : wiP 62 :=
  @wcP 62 2 715827883 (by decide) (by decide) [(1, 1), (2, 3), (31, v0), (62, 715827883)] rfl rfl pr_154
lemma case_63 : wiP 63 :=
  @wcP 63 34 v79 (by decide) (by decide) [(1, 1), (3, 3367), (7, 9904907167), (9, 4248740233), (21, 0x1c154f416ca27257), (63, v79)] rfl rfl pr_239
lemma case_64 : wiP 64 :=
  @wcP 64 9 v24 (by decide) (by decide) [(1, 1), (2, 17), (4, 145), (8, 10657), (16, 59823937), (32, 0x7954fe21e3e81), (64, v24)] rfl rfl pr_220
lemma case_65 : wiP 65 :=
  @wcP 65 2 0x8425296b5bdf (by decide) (by decide) [(1, 1), (5, 31), (13, 8191), (65, 0x8425296b5bdf)] rfl rfl pr_191
lemma case_66 : wiP 66 :=
  @wcP 66 17 v15 (by decide) (by decide) [(1, 1), (2, 33), (3, 817), (6, 273), (11, 0xf2b8c3487b1), (22, 1571638859153), (33, 0x21cebac26c8daeab14c31), (66, v15)] rfl rfl pr_211
lemma case_67 : wiP 67 :=
  @wcP 67 7 v80 (by decide) (by decide) [(1, 1), (67, v80)] rfl rfl pr_240
lemma case_68 : wiP 68 :=
  @wcP 68 3 0x48ec17528a16d (by decide) (by decide) [(1, 1), (2, 5), (4, 13), (17, 129009091), (34, 25854247), (68, 0x48ec17528a16d)] rfl rfl pr_193
lemma case_69 : wiP 69 :=
  @wcP 69 2 0x924925b6db7 (by decide) (by decide) [(1, 1), (3, 7), (23, 8388607), (69, 0x924925b6db7)] rfl rfl pr_184
lemma case_70 : wiP 70 :=
  @wcP 70 3 392943879511 (by decide) (by decide) [(1, 1), (2, 5), (5, 211), (7, 2059), (10, 55), (14, 463), (35, 115160837611), (70, 392943879511)] rfl rfl pr_174
lemma case_71 : wiP 71 :=
  @wcP 71 18 v93 (by decide) (by decide) [(1, 1), (71, v93)] rfl rfl pr_249
lemma case_72 : wiP 72 :=
  @wcP 72 9 v14 (by decide) (by decide) [(1, 1), (2, 17), (3, 217), (4, 145), (6, 73), (8, 10657), (9, 1166833), (12, 5473), (18, 420337), (24, 32950081), (36, 211834943713), (72, v14)] rfl rfl pr_210
lemma case_73 : wiP 73 :=
  @wcP 73 47 v161 (by decide) (by decide) [(1, 1), (73, v161)] rfl rfl pr_254
lemma case_74 : wiP 74 :=
  @wcP 74 4 v12 (by decide) (by decide) [(1, 1), (2, 7), (37, 0x3fff9c0452c5d4aab8d), (74, v12)] rfl rfl pr_208
lemma case_75 : wiP 75 :=
  @wcP 75 20 v76 (by decide) (by decide) [(1, 1), (3, 1141), (5, 723901), (15, 21292360261), (25, 0x1150f990816208312a93751), (75, v76)] rfl rfl pr_236
lemma case_76 : wiP 76 :=
  @wcP 76 3 v2 (by decide) (by decide) [(1, 1), (2, 5), (4, 13), (19, 1161737179), (38, 232557151), (76, v2)] rfl rfl pr_197
lemma case_77 : wiP 77 :=
  @wcP 77 2 v3 (by decide) (by decide) [(1, 1), (7, 127), (11, 2047), (77, v3)] rfl rfl pr_198
lemma case_78 : wiP 78 :=
  @wcP 78 2 22366891 (by decide) (by decide) [(1, 1), (2, 3), (3, 7), (6, 3), (13, 8191), (26, 2731), (39, 9588151), (78, 22366891)] rfl rfl pr_136
lemma case_79 : wiP 79 :=
  @wcP 79 8 v87 (by decide) (by decide) [(1, 1), (79, v87)] rfl rfl pr_245
lemma case_80 : wiP 80 :=
  @wcP 80 2 4278255361 (by decide) (by decide) [(1, 1), (2, 3), (4, 5), (5, 31), (8, 17), (10, 11), (16, 257), (20, 205), (40, 61681), (80, 4278255361)] rfl rfl pr_161
lemma case_81 : wiP 81 :=
  @wcP 81 4 v26 (by decide) (by decide) [(1, 1), (3, 37), (9, 6553), (27, 74266677577), (81, v26)] rfl rfl pr_222
lemma case_82 : wiP 82 :=
  @wcP 82 17 v37 (by decide) (by decide) [(1, 1), (2, 33), (41, 0xb0228ef104d7ea59d8998664432cd0523ac7937691), (82, v37)] rfl rfl pr_233
lemma case_83 : wiP 83 :=
  @wcP 83 6 v85 (by decide) (by decide) [(1, 1), (83, v85)] rfl rfl pr_243
lemma case_84 : wiP 84 :=
  @wcP 84 14 v21 (by decide) (by decide) [(1, 1), (2, 27), (3, 547), (4, 365), (6, 183), (7, 42664987), (12, 33853), (14, 6228223), (21, 39604980363859), (28, 41231186880157), (42, 46092033680239), (84, v21)] rfl rfl pr_217
lemma case_85 : wiP 85 :=
  @wcP 85 2 v8 (by decide) (by decide) [(1, 1), (5, 31), (17, 131071), (85, v8)] rfl rfl pr_204
lemma case_86 : wiP 86 :=
  @wcP 86 2 2932031007403 (by decide) (by decide) [(1, 1), (2, 3), (43, 8796093022207), (86, 2932031007403)] rfl rfl pr_181
lemma case_87 : wiP 87 :=
  @wcP 87 80 v102 (by decide) (by decide) [(1, 1), (3, 18961), (29, 0x31618c235916ada61e386d8961ec1e860959925e8bbcf1), (87, v102)] rfl rfl pr_252
lemma case_88 : wiP 88 :=
  @wcP 88 18 v75 (by decide) (by decide) [(1, 1), (2, 35), (4, 613), (8, 188497), (11, 29996513771599), (22, 2815437325339), (44, 0x728962fde319492d6b04d), (88, v75)] rfl rfl pr_235
lemma case_89 : wiP 89 :=
  @wcP 89 2 v19 (by decide) (by decide) [(1, 1), (89, v19)] rfl rfl pr_215
lemma case_90 : wiP 90 :=
  @wcP 90 2 18837001 (by decide) (by decide) [(1, 1), (2, 3), (3, 7), (5, 31), (6, 3), (9, 73), (10, 11), (15, 151), (18, 57), (30, 331), (45, 14709241), (90, 18837001)] rfl rfl pr_135
lemma case_91 : wiP 91 :=
  @wcP 91 4 v34 (by decide) (by decide) [(1, 1), (7, 14197), (13, 65514541), (91, v34)] rfl rfl pr_230
lemma case_92 : wiP 92 :=
  @wcP 92 4 v18 (by decide) (by decide) [(1, 1), (2, 7), (4, 25), (23, 70274600998837), (46, 0x927b3e8fc9d), (92, v18)] rfl rfl pr_214
lemma case_93 : wiP 93 :=
  @wcP 93 2 v4 (by decide) (by decide) [(1, 1), (3, 7), (31, v0), (93, v4)] rfl rfl pr_199
lemma case_94 : wiP 94 :=
  @wcP 94 12 v74 (by decide) (by decide) [(1, 1), (2, 23), (47, 0x1624f97eabdaadd2be260c56063f60c4427903e8b9d), (94, v74)] rfl rfl pr_234
lemma case_95 : wiP 95 :=
  @wcP 95 34 v160 (by decide) (by decide) [(1, 1), (5, 6300031), (19, 0xaf52c8652c10518f1560d19f), (95, v160)] rfl rfl pr_253
lemma case_96 : wiP 96 :=
  @wcP 96 4 v9 (by decide) (by decide) [(1, 1), (2, 7), (3, 37), (4, 25), (6, 13), (8, 337), (12, 193), (16, 72097), (24, 51361), (32, 4338014017), (48, 3908032321), (96, v9)] rfl rfl pr_205
lemma case_97 : wiP 97 :=
  @wcP 97 26 v163 (by decide) (by decide) [(1, 1), (97, v163)] rfl rfl pr_256
lemma case_98 : wiP 98 :=
  @wcP 98 2 4363953127297 (by decide) (by decide) [(1, 1), (2, 3), (7, 127), (14, 43), (49, v1), (98, 4363953127297)] rfl rfl pr_182
lemma case_99 : wiP 99 :=
  @wcP 99 175 v162 (by decide) (by decide) [(1, 1), (3, 91351), (9, 84708293380201), (11, 0x3cfccc7170a8cce9c08f), (33, 0x1ec50e0a3cc15bb9b678e415a1932c6f1b8a07), (99, v162)] rfl rfl pr_255
lemma case_100 : wiP 100 :=
  @wcP 100 11 v33 (by decide) (by decide) [(1, 1), (2, 21), (4, 221), (5, 61051), (10, 12431), (20, 162612781), (25, 0x5753baabbb37791bd1), (50, 0x18937925af9e799c11), (100, v33)] rfl rfl pr_229

lemma main_proof : OMA.R_oeis_a250201_R1.H1 := by
  intro n hn2 hn100
  interval_cases n
  · exact case_2
  · exact case_3
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · exact case_8
  · exact case_9
  · exact case_10
  · exact case_11
  · exact case_12
  · exact case_13
  · exact case_14
  · exact case_15
  · exact case_16
  · exact case_17
  · exact case_18
  · exact case_19
  · exact case_20
  · exact case_21
  · exact case_22
  · exact case_23
  · exact case_24
  · exact case_25
  · exact case_26
  · exact case_27
  · exact case_28
  · exact case_29
  · exact case_30
  · exact case_31
  · exact case_32
  · exact case_33
  · exact case_34
  · exact case_35
  · exact case_36
  · exact case_37
  · exact case_38
  · exact case_39
  · exact case_40
  · exact case_41
  · exact case_42
  · exact case_43
  · exact case_44
  · exact case_45
  · exact case_46
  · exact case_47
  · exact case_48
  · exact case_49
  · exact case_50
  · exact case_51
  · exact case_52
  · exact case_53
  · exact case_54
  · exact case_55
  · exact case_56
  · exact case_57
  · exact case_58
  · exact case_59
  · exact case_60
  · exact case_61
  · exact case_62
  · exact case_63
  · exact case_64
  · exact case_65
  · exact case_66
  · exact case_67
  · exact case_68
  · exact case_69
  · exact case_70
  · exact case_71
  · exact case_72
  · exact case_73
  · exact case_74
  · exact case_75
  · exact case_76
  · exact case_77
  · exact case_78
  · exact case_79
  · exact case_80
  · exact case_81
  · exact case_82
  · exact case_83
  · exact case_84
  · exact case_85
  · exact case_86
  · exact case_87
  · exact case_88
  · exact case_89
  · exact case_90
  · exact case_91
  · exact case_92
  · exact case_93
  · exact case_94
  · exact case_95
  · exact case_96
  · exact case_97
  · exact case_98
  · exact case_99
  · exact case_100

end A250201H1Proof

theorem OMA.solution : OMA.R_oeis_a250201_R1.H1 :=
  A250201H1Proof.main_proof
