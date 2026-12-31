import OMAStatements.S_oeis_a208599
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.PowerSeries.WellKnown
open OMA.S_oeis_a208599 PowerSeries Finset AddAction

-- Each nonidentity rotation generates all shifts. Its only fixed
-- balanced word is therefore the constant word with label n.
lemma burn (n : ℕ) : 5 * necklaceCount n = Fintype.card (BalancedWord n) + 4 := by
  classical
  have gen : ∀ g : Fin 5, g ≠ 0 → ∀ i : Fin 5, ∃ k : Fin 5, k.val • g = i := by decide
  have fixed (g : Fin 5) (hg : g ≠ 0) : Fintype.card (fixedBy (BalancedWord n) g) = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨⟨fun _ => ⟨n,by omega⟩,by simp⟩,rfl⟩,?_⟩
    rintro ⟨w,hw⟩
    have h (k : ℕ) : (k • g) +ᵥ w = w := by
      induction k with
      | zero => simp
      | succ k ih => rw [succ_nsmul,add_vadd,mem_fixedBy.mp hw,ih]
    have e (i : Fin 5) : w.val i = w.val 0 := by
      obtain ⟨k,rfl⟩ := gen g hg i
      have a : w.val (0+k.val • g) = w.val 0 :=
        congrFun (congrArg Subtype.val (h k.val)) 0
      rwa [zero_add] at a
    have s := w.property
    simp_rw [e] at s
    simp at s
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact Fin.ext ((congrArg Fin.val (e i)).trans (by change _ = n; omega))
  have e := sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (Fin 5) (BalancedWord n)
  have b : Fintype.card (fixedBy (BalancedWord n) (0:Fin 5)) =
      Fintype.card (BalancedWord n) := by
    rw [← Nat.card_eq_fintype_card,show fixedBy (BalancedWord n) (0:Fin 5) = Set.univ by
      ext; simp [mem_fixedBy]]
    simp
  rw [Fin.sum_univ_five,b,fixed 1 (by decide),fixed 2 (by decide),fixed 3 (by decide),
    fixed 4 (by decide),Fintype.card_fin] at e
  unfold necklaceCount
  rw [Nat.card_eq_fintype_card]
  omega

noncomputable section
abbrev R := PowerSeries ℚ

-- The same fifth difference extracts the bounded word count at step
-- 2n+1 and gives the final recurrence at step 1.
lemma diff (F : R) (d m : ℕ) :
    coeff m (F*(1-X^d)^5) = coeff m F -
      5*(if d ≤ m then coeff (m-d) F else 0) +
      10*(if d*2 ≤ m then coeff (m-d*2) F else 0) -
      10*(if d*3 ≤ m then coeff (m-d*3) F else 0) +
      5*(if d*4 ≤ m then coeff (m-d*4) F else 0) -
      (if d*5 ≤ m then coeff (m-d*5) F else 0) := by
  rw [show F*(1-X^d)^5 = F-C 5*(F*X^d)+C 10*(F*(X^d)^2)-
    C 10*(F*(X^d)^3)+C 5*(F*(X^d)^4)-F*(X^d)^5 by simp only [map_ofNat]; ring]
  simp only [map_sub,map_add,coeff_C_mul,← pow_mul,coeff_mul_X_pow']

def p (x : ℚ) := (23*x^4+46*x^3+37*x^2+14*x)/12+1
lemma formula (n : ℕ) (hn : 1 ≤ n) : (necklaceCount n : ℚ) = p n := by
  let S := ∑ i : Fin (2*n+1), (X:R)^i.val
  let B : R := mk fun k => ((4+k).choose 4 : ℚ)
  have c : (Fintype.card (BalancedWord n) : ℚ) = coeff (5*n) (S^5) := by
    unfold S
    rw [Fintype.sum_pow,map_sum]
    simp only [prod_pow_eq_pow_sum,coeff_X_pow,eq_comm (a:=5*n)]
    simp [BalancedWord,Fintype.card_subtype,sum_boole]
  have b : B*(1-X)^5=1 := mk_add_choose_mul_one_sub_pow_eq_one ℚ 4
  have s : S*(1-X) = 1-X^(2*n+1) := by
    unfold S
    rw [Fin.sum_univ_eq_sum_range (fun i => (X:R)^i),geom_sum_mul_neg]
  have t : S^5=B*(1-X^(2*n+1))^5 := by
    rw [← s,mul_pow,mul_left_comm, b,mul_one]
  have e : 5*(necklaceCount n : ℚ) = (Fintype.card (BalancedWord n) : ℚ)+4 := by
    exact_mod_cast burn n
  rw [c,t,diff] at e
  rw [if_pos (by omega),if_neg (by omega : ¬ (2*n+1)*3 ≤ 5*n),
    if_neg (by omega : ¬ (2*n+1)*4 ≤ 5*n),if_neg (by omega : ¬ (2*n+1)*5 ≤ 5*n)] at e
  by_cases u : n=1
  · subst n
    norm_num [B,coeff_mk,Nat.choose] at e
    norm_num [p]
    linarith
  rw [if_pos (by omega)] at e
  simp only [B,coeff_mk,show 4+(5*n-(2*n+1))=3*n+3 by omega,
    show 4+(5*n-(2*n+1)*2)=n+2 by omega] at e
  norm_num [Nat.cast_choose_eq_descPochhammer_div,descPochhammer_succ_right] at e
  unfold p
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a208599.main := by
  have recu (m : ℕ) : (necklaceCount (m+6):ℚ) =
      5*necklaceCount (m+5)-10*necklaceCount (m+4)+10*necklaceCount (m+3)-
      5*necklaceCount (m+2)+necklaceCount (m+1) := by
    simp only [formula _ (by omega : 1 ≤ m+6),formula _ (by omega : 1 ≤ m+5),
      formula _ (by omega : 1 ≤ m+4),formula _ (by omega : 1 ≤ m+3),
      formula _ (by omega : 1 ≤ m+2),formula _ (by omega : 1 ≤ m+1),p]
    push_cast
    ring
  constructor
  · rw [show X*(11+22*X+16*X^2-4*X^3+X^4:R) =
      C 11*X^1+C 22*X^2+C 16*X^3-C 4*X^4+X^5 by simp only [map_ofNat];ring]
    ext n
    rw [← pow_one (X:R),diff]
    simp only [pow_one,coeff_mk,map_add,map_sub,coeff_C_mul,coeff_X_pow,coeff_X]
    by_cases h : n<6
    · interval_cases n <;> norm_num [formula,p]
    obtain ⟨m,rfl⟩ : ∃ m,n=m+6 := ⟨n-6,by omega⟩
    simp (disch:=omega) only [Nat.reduceMul,if_pos,if_neg,
      show m+6-1=m+5 by omega,show m+6-2=m+4 by omega,show m+6-3=m+3 by omega,
      show m+6-4=m+2 by omega,show m+6-5=m+1 by omega]
    linarith only [recu m]
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n=m+6 := ⟨n-6,by omega⟩
  exact recu m
