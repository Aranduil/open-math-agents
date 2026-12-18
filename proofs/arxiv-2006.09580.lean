import OMAStatements.S_arxiv_2006_09580

-- Problem: Severi dimensions for unicuspidal curves

open OMA.S_arxiv_2006_09580 Polynomial

namespace OMA

abbrev exampleProfile := [16,18,20,22,24,26,28,30,71,95,96]
abbrev exampleExps (i : Fin 12) : Fin 97 := (![0,16,18,20,22,24,26,28,30,71,95,96] : Fin 12 → Fin 97) i

def exampleS : AddSubmonoid ℕ where
  carrier := {s | s = 0 ∨ (16 ≤ s ∧ s % 2 = 0) ∨ s = 71 ∨ (87 ≤ s ∧ s % 2 = 1)}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    change a = 0 ∨ (16 ≤ a ∧ a % 2 = 0) ∨ a = 71 ∨ (87 ≤ a ∧ a % 2 = 1) at ha
    change b = 0 ∨ (16 ≤ b ∧ b % 2 = 0) ∨ b = 71 ∨ (87 ≤ b ∧ b % 2 = 1) at hb
    change a+b = 0 ∨ (16 ≤ a+b ∧ (a+b) % 2 = 0) ∨ a+b = 71 ∨ (87 ≤ a+b ∧ (a+b) % 2 = 1)
    omega

lemma memExampleS (s : ℕ) : s ∈ exampleS ↔ s = 0 ∨ (16 ≤ s ∧ s % 2 = 0) ∨ s = 71 ∨ (87 ≤ s ∧ s % 2 = 1) := Iff.rfl

instance (s : ℕ) : Decidable (s ∈ exampleS) :=
  inferInstanceAs (Decidable (s = 0 ∨ (16 ≤ s ∧ s % 2 = 0) ∨ s = 71 ∨ (87 ≤ s ∧ s % 2 = 1)))

lemma exampleClosure : AddSubmonoid.closure (Set.range fun i => (exampleExps i).val) = exampleS := by
  apply le_antisymm
  · apply AddSubmonoid.closure_le.mpr
    rintro s ⟨i,rfl⟩
    have h : ∀ i : Fin 12, (exampleExps i).val ∈ exampleS := by decide +kernel
    exact h i
  · intro s hs
    induction s using Nat.strong_induction_on with
    | h s ih =>
      have hsmall : ∀ t : Fin 31, (t.val ∈ exampleS) → ∃ i : Fin 12, (exampleExps i).val = t.val := by decide +kernel
      by_cases h : s < 31
      · obtain ⟨i, hi⟩ := hsmall ⟨s,h⟩ hs
        exact AddSubmonoid.subset_closure ⟨i,hi⟩
      · rw [memExampleS] at hs
        by_cases he : s % 2 = 0
        · have hsub : s - 16 ∈ exampleS := by rw [memExampleS]; omega
          have h16 : 16 ∈ AddSubmonoid.closure (Set.range fun i => (exampleExps i).val) := AddSubmonoid.subset_closure ⟨1,rfl⟩
          convert add_mem (ih (s-16) (by omega) hsub) h16 using 1; omega
        · have h71 : 71 ∈ AddSubmonoid.closure (Set.range fun i => (exampleExps i).val) := AddSubmonoid.subset_closure ⟨9,rfl⟩
          by_cases hh : s = 71
          · simpa [hh] using h71
          have hsub : s - 71 ∈ exampleS := by rw [memExampleS]; omega
          convert add_mem (ih (s-71) (by omega) hsub) h71 using 1; omega

lemma monomialValues {n : ℕ} (a : Fin n → ℕ) (S : AddSubmonoid ℕ) (hS : AddSubmonoid.closure (Set.range a) = S) :
    {s : ℕ | ∃ (e : ℕ) (P : MvPolynomial (Fin n) ℂ), P.IsHomogeneous e ∧ (MvPolynomial.eval₂ C (fun i => (X : ℂ[X]) ^ a i) P).trailingDegree = (s : ℕ∞)} = (S : Set ℕ) := by
  let φ := MvPolynomial.eval₂Hom (R := ℂ) C (fun i : Fin n => (X : ℂ[X]) ^ a i)
  have ha (i) : a i ∈ S := hS ▸ AddSubmonoid.subset_closure ⟨i,rfl⟩
  have support (P : MvPolynomial (Fin n) ℂ) : ∀ s : ℕ, s ∉ S → (φ P).coeff s = 0 := by
    induction P using MvPolynomial.induction_on with
    | C b =>
      intro s hs
      have hs' : s ≠ 0 := fun h => hs (h.symm ▸ S.zero_mem)
      simp [φ, coeff_C, hs']
    | add P Q hp hq =>
      intro s hs
      rw [map_add, coeff_add, hp s hs, hq s hs, add_zero]
    | mul_X P i hp =>
      intro s hs
      have he : φ (MvPolynomial.X i) = X ^ a i := by simp [φ]
      rw [map_mul, he, coeff_mul_X_pow']
      split_ifs with hle
      · exact hp _ (fun h => hs (Nat.sub_add_cancel hle ▸ S.add_mem h (ha i)))
      · rfl
  ext s
  constructor
  · rintro ⟨e,P,_,hp⟩
    change (φ P).trailingDegree = s at hp
    by_contra hs
    have hne : φ P ≠ 0 := by intro h; simp [h] at hp
    have hp' : (φ P).natTrailingDegree = s := by simpa [trailingDegree_eq_natTrailingDegree hne] using hp
    exact coeff_natTrailingDegree_ne_zero.mpr hne (hp' ▸ support P s hs)
  · intro hs
    change s ∈ S at hs
    rw [← hS] at hs
    change ∃ (e : ℕ) (P : MvPolynomial (Fin n) ℂ), P.IsHomogeneous e ∧ (φ P).trailingDegree = s
    induction hs using AddSubmonoid.closure_induction with
    | mem s hs =>
      obtain ⟨i,rfl⟩ := hs
      exact ⟨1, MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i, by simp [φ]⟩
    | zero => exact ⟨0, MvPolynomial.C 1, MvPolynomial.isHomogeneous_C _ _, by simp [φ]⟩
    | add s t hs ht ihs iht =>
      obtain ⟨e,P,hP,hp⟩ := ihs
      obtain ⟨f,Q,hQ,hq⟩ := iht
      exact ⟨e+f, P*Q, hP.mul hQ, by rw [map_mul, trailingDegree_mul, hp, hq, Nat.cast_add]⟩

lemma monomialVanishing {n : ℕ} (a : Fin n → ℕ) :
    {s : ℕ | ∃ c : Fin n → ℂ, (∑ i, C (c i) * (X : ℂ[X]) ^ a i).trailingDegree = (s : ℕ∞)} = Set.range a := by
  classical
  have ce (c : Fin n → ℂ) (s : ℕ) : (∑ i, C (c i) * (X : ℂ[X]) ^ a i).coeff s = ∑ i, if a i = s then c i else 0 := by
    simp [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, eq_comm]
  ext s
  constructor
  · rintro ⟨c,hc⟩
    by_contra h
    let P : ℂ[X] := ∑ i, C (c i) * X ^ a i
    change P.trailingDegree = s at hc
    have hp : P ≠ 0 := by intro hz; simp [hz] at hc
    have hs : P.natTrailingDegree = s := by simpa [trailingDegree_eq_natTrailingDegree hp] using hc
    apply (coeff_natTrailingDegree_ne_zero.mpr hp)
    rw [hs, show P.coeff s = _ from ce c s]
    exact Finset.sum_eq_zero (fun i _ => if_neg (fun hi => h ⟨i,hi⟩))
  · rintro ⟨i,rfl⟩
    refine ⟨fun j => if i = j then 1 else 0, ?_⟩
    have h : (∑ j, C (if i = j then 1 else 0) * (X : ℂ[X]) ^ a j) = X ^ a i := by
      simp [apply_ite C]
    rw [h, trailingDegree_X_pow]

def exampleFrame (i : Fin 12) (j : Fin 97) : ℂ := if j = exampleExps i then 1 else 0

lemma exampleLocalSome (z : ℂ) (i : Fin 12) : localPoly (n := 11) (d := 96) exampleFrame (some z) i = (X + C z) ^ (exampleExps i).val := by
  simp [localPoly, exampleFrame, Finset.sum_ite_eq']

lemma exampleLocalNone (i : Fin 12) : localPoly (n := 11) (d := 96) exampleFrame none i = (X : ℂ[X]) ^ (96 - (exampleExps i).val) := by
  simp [localPoly, exampleFrame, Finset.sum_ite_eq']

lemma examplePointSome (z : ℂ) (i : Fin 12) : pointValue (n := 11) (d := 96) exampleFrame (some z) i = z ^ (exampleExps i).val := by
  simp [pointValue, exampleLocalSome, coeff_X_add_C_pow]

lemma examplePointNone (i : Fin 12) : pointValue (n := 11) (d := 96) exampleFrame none i = if 96 - (exampleExps i).val = 0 then 1 else 0 := by
  simp [pointValue, exampleLocalNone, coeff_X_pow, eq_comm]

lemma exampleExpsInj : Function.Injective exampleExps := by decide +kernel

lemma exampleLocalZero (i : Fin 12) : localPoly (n := 11) (d := 96) exampleFrame (some 0) i = (X : ℂ[X]) ^ (exampleExps i).val := by
  simp [exampleLocalSome]

lemma exampleValid : ValidFrame (n := 11) (d := 96) exampleFrame := by
  constructor
  · intro p
    cases p with
    | none => exact ⟨11, by simp [examplePointNone]⟩
    | some z => exact ⟨0, by rw [examplePointSome]; change z ^ 0 ≠ 0; simp⟩
  · have h := ((Polynomial.basisMonomials ℂ).linearIndependent).comp _ (Fin.val_injective.comp exampleExpsInj)
    rw [Polynomial.coe_basisMonomials] at h
    convert h using 1
    funext i
    rw [exampleLocalZero, Polynomial.X_pow_eq_monomial]
    rfl

lemma exampleSeparates : Separates (n := 11) (d := 96) exampleFrame := by
  intro p q hpq
  cases p with
  | none =>
    cases q with
    | none => exact (hpq rfl).elim
    | some z => exact ⟨11, 0, by rw [examplePointNone, examplePointSome, examplePointNone, examplePointSome]; change 1 * z^0 ≠ 0 * z^96; simp⟩
  | some x =>
    cases q with
    | none => exact ⟨0, 11, by rw [examplePointSome, examplePointNone, examplePointSome, examplePointNone]; change x^0 * 1 ≠ x^96 * 0; simp⟩
    | some y =>
      by_contra! h
      have h₁ := h 0 10
      have h₂ := h 0 11
      rw [examplePointSome, examplePointSome, examplePointSome, examplePointSome] at h₁ h₂
      change x^0 * y^95 = x^95 * y^0 at h₁
      change x^0 * y^96 = x^96 * y^0 at h₂
      simp only [pow_zero, one_mul, mul_one] at h₁ h₂
      apply hpq
      congr 1
      by_cases hx : x = 0
      · subst x
        simp at h₁
        exact h₁.symm
      · have he : y^95 * y = x^95 * x := by simpa only [← pow_succ] using h₂
        rw [h₁] at he
        exact (mul_left_cancel₀ (pow_ne_zero 95 hx) he).symm

lemma exampleNotImmersed : ¬ Immersed (n := 11) (d := 96) exampleFrame (some 0) := by
  suffices h : ∀ i : Fin 12, (localPoly (n := 11) (d := 96) exampleFrame (some 0) i).coeff 1 = 0 by
    rintro ⟨i,j,hij⟩
    simp [h] at hij
  intro i
  rw [exampleLocalZero, coeff_X_pow, if_neg]
  have hk : ∀ i : Fin 12, (exampleExps i).val ≠ 1 := by decide +kernel
  exact (hk i).symm

lemma exampleOtherImmersed (p : Option ℂ) (hp : p ≠ some 0) : Immersed (n := 11) (d := 96) exampleFrame p := by
  cases p with
  | none =>
    refine ⟨11, 10, ?_⟩
    rw [examplePointNone, examplePointNone, exampleLocalNone, exampleLocalNone]
    change 1 * (X^1 : ℂ[X]).coeff 1 ≠ 0 * (X^0 : ℂ[X]).coeff 1
    simp
  | some z =>
    have hz : z ≠ 0 := fun h => hp (congrArg some h)
    refine ⟨0, 1, ?_⟩
    rw [examplePointSome, examplePointSome, exampleLocalSome, exampleLocalSome]
    change z^0 * ((X + C z)^16).coeff 1 ≠ z^16 * ((X + C z)^0).coeff 1
    simp [coeff_X_add_C_pow, show (1 : ℂ[X]).coeff 1 = 0 by simp [coeff_one], hz]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma exampleNonempty : (Stratum 11 96 exampleS exampleProfile).Nonempty := by
  refine ⟨exampleFrame, exampleValid, exampleSeparates, some 0, exampleNotImmersed, exampleOtherImmersed, ?_, ?_⟩
  · unfold ValueSet
    rw [funext exampleLocalZero]
    exact monomialValues _ _ exampleClosure
  · unfold VanishingSet
    rw [funext exampleLocalZero, monomialVanishing]
    have hf : ∀ i : Fin 12, (exampleExps i).val ∈ (0 :: exampleProfile) := by decide +kernel
    have hb : ∀ t : Fin 97, t.val ∈ (0 :: exampleProfile) → ∃ i : Fin 12, (exampleExps i).val = t.val := by decide +kernel
    ext s
    change (∃ i : Fin 12, (exampleExps i).val = s) ↔ s ∈ insert 0 (↑exampleProfile.toFinset : Set ℕ)
    simp only [Set.mem_insert_iff, Finset.mem_coe, List.mem_toFinset, ← List.mem_cons]
    constructor
    · rintro ⟨i,rfl⟩
      exact hf i
    · intro hs
      have hh : ∀ x ∈ (0 :: exampleProfile), x < 97 := by decide +kernel
      exact hb ⟨s, hh s hs⟩ hs

abbrev exampleG := (Finset.range 86).filter (fun x => (x < 16 ∧ x ≠ 0) ∨ (x % 2 = 1 ∧ x ≠ 71))
abbrev exampleColumns := columns exampleProfile 86

lemma exampleGaps : gapsBelow exampleS 86 = exampleG := by
  ext s
  simp only [gapsBelow, Finset.mem_filter, Finset.mem_range, memExampleS, exampleG]
  omega

def fastDet : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n + 1, A => ∑ j, (-1) ^ j.val * A 0 j * fastDet n (A.submatrix Fin.succ j.succAbove)

lemma fastDet_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : fastDet n A = A.det := by
  induction n with
  | zero => simp [fastDet]
  | succ n ih => simp only [fastDet, ih, Matrix.det_succ_row_zero (A := A)]

def fastGram (l : List (ℕ × List ℤ)) : ℤ :=
  fastDet l.length (Matrix.of fun i j => (List.zipWith (· * ·) l[i].2 l[j].2).sum)

def fastCircuit (l : List (ℕ × List ℤ)) : Bool :=
  fastGram l == 0 && (List.range l.length).all (fun i => fastGram (l.eraseIdx i) != 0)

lemma fastCircuit_eq (l : List (ℕ × List ℤ)) : fastCircuit l = circuit l := by
  simp [fastCircuit, fastGram, fastDet_eq, circuit, gramDet]

def exampleCircuits : Finset (Finset (Fin 23)) := {
  {9,13,16}, {8,11,19}, {7,10,21}, {6,14,17}, {6,9,22}, {5,10,20}, {4,15,18}, {4,9,21}, {2,14,18},
  {2,9,19}, {1,13,17}, {0,12,16},
  {6,10,12,13}, {5,8,13,14}, {4,11,12,14}, {4,7,9,10}, {3,7,13,15}, {3,5,10,11}, {2,11,12,15},
  {2,8,9,11}, {2,5,6,7}, {2,4,14,15}, {1,10,12,14}, {1,7,9,11}, {1,6,13,14}, {1,5,6,8},
  {1,4,10,11}, {1,3,4,5}, {1,2,7,8}, {0,9,12,13}, {0,6,9,10}, {0,4,6,7}, {0,2,4,5}, {0,1,2,3},
  {7,11,16,17}, {19,20,21,22}, {17,18,20,21}, {17,18,19,22}, {14,15,19,21},
  {5,11,16,18}, {5,7,17,18}, {3,10,16,18}, {2,6,17,18}, {2,13,16,19},
  {3,4,5,6,8}, {1,3,4,6,8}, {0,2,3,7,8}, {0,1,3,7,8} }

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma exampleDefect : 814 ≤ defect exampleG exampleProfile 86 := by
  change 814 ≤ ∑ I ∈ (Finset.univ : Finset (Fin exampleColumns.length)).powerset, circuitWeight exampleG exampleColumns I
  have hsub : exampleCircuits ⊆ (Finset.univ : Finset (Fin exampleColumns.length)).powerset := by
    intro I _
    exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
  simp only [circuitWeight, ← fastCircuit_eq]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma examplePredict (S : AddSubmonoid ℕ) (hg : gapsBelow S 86 = exampleG) : predicted S exampleProfile 86 < 0 := by
  classical
  unfold predicted
  simp only [hg]
  have hterms : (∑ s ∈ Finset.range (2 * exampleG.card + 1),
      (((irreducibleParts exampleProfile s).length - 1) * rho exampleG s : ℕ)) = 434 := by decide +kernel
  have hbound (I : Finset ℕ) (hI : I ⊆ Finset.range (2 * exampleG.card + 1)) : (∑ s ∈ I,
      (↑(((irreducibleParts exampleProfile s).length - 1) * rho exampleG s : ℕ) : ℤ)) ≤ 434 := by
    rw [← Nat.cast_sum, ← Nat.cast_ofNat (n := 434) (R := ℤ), Int.ofNat_le, ← hterms]
    exact Finset.sum_le_sum_of_subset hI
  have hram : (exampleProfile.zipIdx 1 |>.map (fun x => (x.1 : ℤ) - (x.2 : ℤ))).sum = 380 := by decide +kernel
  have hd : (814 : ℤ) ≤ (defect exampleG exampleProfile 86 : ℤ) := by exact_mod_cast exampleDefect
  rw [hram]
  calc
    _ ≤ (380 : ℤ) + 434 - 0 - 814 - 1 := by
      gcongr
      · exact hbound _ (Finset.filter_subset _ _)
      · exact Int.natCast_nonneg _
    _ < 0 := by decide

end OMA

set_option maxRecDepth 10000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2006_09580.main) := by
  intro h
  have hcond (x : ℕ) (hx : 86 ≤ x) : x ∈ OMA.exampleS := by rw [OMA.memExampleS]; omega
  have hmin (c' : ℕ) (hc' : c' < 86) : ∃ x, c' ≤ x ∧ x ∉ OMA.exampleS := ⟨85, by omega, by decide⟩
  have hdeg : max 11 (2 * (gapsBelow OMA.exampleS 86).card - 2) ≤ 96 := by
    rw [OMA.exampleGaps]
    decide +kernel
  have hpos (a : ℕ) (ha : a ∈ OMA.exampleProfile) : 0 < a := by
    have hm : 0 ∉ OMA.exampleProfile := by decide
    exact Nat.pos_of_ne_zero (fun e => hm (e ▸ ha))
  have hh := h 11 96 86 OMA.exampleS OMA.exampleProfile (by decide) (by decide) hpos hcond hmin hdeg OMA.exampleNonempty
  have hnonneg : (0 : ℤ) ≤ (codimension (Stratum 11 96 OMA.exampleS OMA.exampleProfile) : ℤ) := Int.natCast_nonneg _
  exact (not_lt_of_ge (hh ▸ hnonneg)) (OMA.examplePredict _ OMA.exampleGaps)
