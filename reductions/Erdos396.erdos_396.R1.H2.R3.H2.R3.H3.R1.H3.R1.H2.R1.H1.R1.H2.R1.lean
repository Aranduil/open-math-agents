import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-! A uniform small-prime estimate in a coprime progression.
Related counting arguments by @yuka30240 in the other Erdos396 tree
(R2.H2.R1.H2.R2.H3.R3.H3.R2) use intervals of consecutive integers.
Here a quotient and a digit vector code progression indices directly.
The bound is independent of the factorial multiplier. A logarithmic
weight absorbs all scales at once, giving an explicit loss and a single
cutoff for the residual large-prime problem. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
open Finset
open scoped Classical

theorem digits_determine (p m x y : ℕ)
    (h : ∀ i < m, x / p ^ i % p = y / p ^ i % p) : x % p ^ m = y % p ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    have rem := ih (fun i hi => h i (by omega))
    rw [pow_succ]
    have eq (z : ℕ) : z % (p^m*p) = z % p^m + p^m * (z / p^m % p) := by
      have hh := Nat.mod_add_div (z % (p^m*p)) (p^m)
      rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at hh
      exact hh.symm
    rw [eq x,eq y,rem,h m (by omega)]

theorem count_one (T k M p d : ℕ) (hp : 3 ≤ p) (cop : p.Coprime M) (hm : 0 < M)
    (hs : p^(d+1) ≤ T) (s : Finset ℕ) (sub : s ⊆ range T)
    (last : ∀ u ∈ s, (M * (u+1)-1) % p ≤ k)
    (low : ∀ u ∈ s, ∀ i : ℕ, 2 * (((M * (u+1)-1) / p^(i+1)) % p) < p) :
    (s.card : ℝ) ≤ 2 * (↑(T/p) : ℝ) * (k+1) * (2/3 : ℝ)^d := by
  let P := p^(d+1)
  let A := T/P+1
  let b := (p+1)/2
  have hb : 0 < b := by unfold b; omega
  have hP : 0 < P := pow_pos (by omega) _
  let f (u : ℕ) := M * (u+1)-1
  let w (u : ℕ) (i : Fin d) : Fin b :=
    ⟨((f u / p^(i.val+1)) % p) % b,Nat.mod_lt _ hb⟩
  let code (u : ℕ) := (u/P, f u % p, w u)
  have hc : s.card ≤ ((range A) ×ˢ (range (k+1)) ×ˢ (univ : Finset (Fin d → Fin b))).card := by
    apply card_le_card_of_injOn code
    · intro u hu
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (sub hu)).le)),
        mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (last u hu)),mem_univ _⟩⟩
    · intro u hu v hv e
      obtain ⟨eq,eq'⟩ := Prod.mk.inj e
      obtain ⟨er,ew⟩ := Prod.mk.inj eq'
      have modEq : Nat.ModEq P (f u) (f v) := by
        apply digits_determine
        intro j hj
        cases j with
        | zero => simpa using er
        | succ i =>
          have he := congrArg Fin.val (congrFun ew (⟨i,by omega⟩ : Fin d))
          have less (a : ℕ) (ha : a ∈ s) : f a / p^(i+1) % p < b := by
            have hh := low a ha i
            dsimp [f,b]
            omega
          change (f u / p^(i+1) % p) % b = (f v / p^(i+1) % p) % b at he
          rwa [Nat.mod_eq_of_lt (less u hu),Nat.mod_eq_of_lt (less v hv)] at he
      have add (a : ℕ) : f a + 1 = M*(a+1) :=
        Nat.sub_add_cancel (Nat.mul_pos hm (by omega))
      have em := modEq.add_right 1
      rw [add,add] at em
      have eu : u % P = v % P := Nat.ModEq.add_right_cancel' 1
        (Nat.ModEq.cancel_left_of_coprime (cop.pow_left (d+1)) em)
      change u/P = v/P at eq
      exact (Nat.mod_add_div u P).symm.trans (by rw [eu,eq,Nat.mod_add_div])
  have cnt : s.card ≤ A * ((k+1)*b^d) := by simpa using hc
  have hA : A*p^d ≤ 2*(T/p) := by
    have e : T/P = T/p/p^d := by rw [Nat.div_div_eq_div_mul,show P = p*p^d from pow_succ' ..]
    have hx : p^d ≤ T/p := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [← pow_succ])
    unfold A
    rw [e,Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self (T/p) (p^d)
    omega
  have hb' : (b : ℝ) ≤ p * (2/3 : ℝ) := by
    have : 3 * (b : ℝ) ≤ 2*p := by exact_mod_cast (show 3*b ≤ 2*p by unfold b; omega)
    linarith
  have ha' : (A : ℝ) * (p : ℝ)^d ≤ 2*↑(T/p) := by exact_mod_cast hA
  calc
    _ ≤ (A : ℝ) * ((k+1)*(b : ℝ)^d) := by exact_mod_cast cnt
    _ ≤ (A : ℝ) * ((k+1)*((p : ℝ)*(2/3 : ℝ))^d) := by gcongr
    _ = ((A : ℝ) * (p : ℝ)^d) * (k+1) * (2/3 : ℝ)^d := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

theorem decay (r d : ℕ) (h : r ≤ d) :
    ((d : ℝ)+2)*(2/3 : ℝ)^d ≤ ((r : ℝ)+2)*(2/3 : ℝ)^r := by
  induction d, h using Nat.le_induction with
  | base => exact le_rfl
  | succ d _ ih =>
    refine le_trans ?_ ih
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ d by positivity)
      (show 0 ≤ (2/3 : ℝ)^d by positivity)]

theorem charge (T k M p r : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (cop : p.Coprime M) (hm : 0 < M)
    (ht : 2 ≤ T) (small : p^(r+1) ≤ T) (s : Finset ℕ) (sub : s ⊆ range T)
    (last : ∀ u ∈ s, (M * (u+1)-1) % p ≤ k)
    (low : ∀ u ∈ s, ∀ i : ℕ, 2 * (((M * (u+1)-1) / p^(i+1)) % p) < p) :
    (s.card : ℝ) * Real.log (T : ℝ) ≤
      (2 * ((k : ℝ)+1) * (r+2) * (2/3 : ℝ)^r) * (↑(T/p) * Real.log (p : ℝ)) := by
  let d := Nat.log p T - 1
  have htlog := Nat.le_log_of_pow_le hp.one_lt small
  have hrd : r ≤ d := by unfold d; omega
  have e : d+1 = Nat.log p T := by unfold d; omega
  have hs : p^(d+1) ≤ T := by rw [e]; exact Nat.pow_log_le_self _ (by omega)
  have he : T < p^(d+2) := by
    rw [show d+2 = (Nat.log p T).succ by omega]
    exact Nat.lt_pow_succ_log_self hp.one_lt _
  have lt : Real.log (T : ℝ) ≤ ((d : ℝ)+2)*Real.log (p : ℝ) := by
    have h := Real.log_le_log (show (0 : ℝ) < T by positivity)
      (show (T : ℝ) ≤ (p : ℝ)^(d+2) by exact_mod_cast he.le)
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have lp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.pos)
  have lT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega))
  calc
    _ ≤ (2 * (↑(T/p) : ℝ) * (k+1) * (2/3 : ℝ)^d) * (((d : ℝ)+2)*Real.log (p : ℝ)) :=
      mul_le_mul (count_one T k M p d hp3 cop hm hs s sub last low) lt lT (by positivity)
    _ = (2 * ((k : ℝ)+1)) * (((d : ℝ)+2) * (2/3 : ℝ)^d) * (↑(T/p) * Real.log (p : ℝ)) := by ring
    _ ≤ (2 * ((k : ℝ)+1)) * (((r : ℝ)+2) * (2/3 : ℝ)^r) * (↑(T/p) * Real.log (p : ℝ)) := by
      have := decay r d hrd
      gcongr
    _ = _ := by ring

def H1 : Prop :=
  ∀ (X : ℕ) (s : Finset ℕ), 2 ≤ X → (∀ p ∈ s, p.Prime) →
    (∑ p ∈ s, (↑(X / p) : ℝ) * Real.log (p : ℝ)) ≤ X * Real.log (X : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C r : ℕ, 2 ≤ C ∧
    (2 * ((k : ℝ)+1) * (r+2) * (2/3 : ℝ)^r) * (2*C) ≤ 1 ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 1), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → T < p^(r+1) → ∀ i ≤ k, n % p = i →
          ∃ j : ℕ, 1 ≤ j ∧ p ≤ 2 * ((n / p ^ (j - 1)) % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro mass tail k hk
  obtain ⟨C,r,hC,margin,h⟩ := tail k hk
  refine ⟨2*C,by omega,?_⟩
  intro B₀
  obtain ⟨B,hB,h⟩ := h B₀
  refine ⟨B,hB,?_⟩
  intro T₀
  obtain ⟨T,hT,S,sub,size,good⟩ := h (max T₀ 2)
  have ht : 2 ≤ T := by omega
  let M := B.factorial ^ (k+1)
  have hm : 0 < M := pow_pos (Nat.factorial_pos _) _
  let f (u : ℕ) := M * (u+1)-1
  let P := (range (T+1)).filter (fun p => p.Prime ∧ B < p ∧ p^(r+1) ≤ T)
  let bad (p : ℕ) := (range T).filter fun u => f u % p ≤ k ∧
    ∀ i : ℕ, 2 * ((f u / p^(i+1)) % p) < p
  let U := P.biUnion bad
  let w : ℝ := 2 * ((k : ℝ)+1) * (r+2) * (2/3 : ℝ)^r
  have hw : 0 ≤ w := by unfold w; positivity
  have lp : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have small : (U.card : ℝ) ≤ w * T := by
    apply le_of_mul_le_mul_right _ lp
    calc
      _ ≤ ((∑ p ∈ P, (bad p).card : ℕ) : ℝ) * Real.log (T : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show U.card ≤ _ from card_biUnion_le)) lp.le
      _ = ∑ p ∈ P, ((bad p).card : ℝ) * Real.log (T : ℝ) := by rw [Nat.cast_sum,sum_mul]
      _ ≤ ∑ p ∈ P, w * (↑(T/p) * Real.log (p : ℝ)) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨_,prime,big,low⟩ := mem_filter.mp hp
        have cop : p.Coprime M := (prime.coprime_factorial_of_lt big).pow_right _
        exact charge T k M p r prime (by omega) cop hm ht low (bad p) (filter_subset _ _)
          (fun u hu => (mem_filter.mp hu).2.1) (fun u hu => (mem_filter.mp hu).2.2)
      _ ≤ _ := by
        rw [← mul_sum,mul_assoc w (T : ℝ) (Real.log (T : ℝ))]
        exact mul_le_mul_of_nonneg_left (mass T P ht (fun p hp => (mem_filter.mp hp).2.1)) hw
  have cost : 2*C*U.card ≤ T := by
    have e : 2*(C : ℝ)*U.card ≤ (T : ℝ) := by
      calc
        _ ≤ 2*(C : ℝ)*(w*T) := mul_le_mul_of_nonneg_left small (by positivity)
        _ = w*(2*C)*T := by ring
        _ ≤ 1*(T : ℝ) := mul_le_mul_of_nonneg_right margin (by positivity)
        _ = _ := one_mul _
    exact_mod_cast e
  refine ⟨T,by omega,S \ U,(sdiff_subset.trans sub),?_,?_⟩
  · have hsize : S.card ≤ (S \ U).card + U.card := card_le_card_sdiff_add_card
    nlinarith [Nat.mul_le_mul_left (2*C) hsize]
  intro u hu
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hu
  change ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, f u % p = i →
    ∃ j : ℕ, 1 ≤ j ∧ p ≤ 2 * ((f u / p ^ (j - 1)) % p)
  intro p prime big i hi eq
  by_cases large : T < p^(r+1)
  · exact good u hs p prime big large i hi eq
  by_contra fail
  apply hn
  have ple : p ≤ T := le_trans (Nat.le_self_pow (by omega) p) (le_of_not_gt large)
  apply mem_biUnion.mpr
  refine ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),prime,big,by omega⟩,
    mem_filter.mpr ⟨sub hs,by omega,?_⟩⟩
  intro j
  by_contra! h
  exact fail ⟨j+2,by omega,h⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1

