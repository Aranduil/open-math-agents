import OMAReductions.R_oeis_a202940_R1
import Mathlib

namespace ThreeDigitCubes
open Polynomial

private theorem split_decimal (f : ℕ → ℕ) (l : ℕ) :
    (∑ i ∈ Finset.range (l+1), f i * 10^i) =
    f 0 + 10 * ∑ i ∈ Finset.range l, f (i+1) * 10^i := by
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp only [pow_zero,mul_one,pow_succ]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

theorem digit_of_sum (k l : ℕ) (f : ℕ → ℕ) (hk : k < l) (hl : ∀ j < k, f j < 10) :
    ((∑ i ∈ Finset.range l, f i * 10^i) / 10^k) % 10 = f k % 10 := by
  induction k generalizing l f with
  | zero =>
    cases l with
    | zero => omega
    | succ l => simp [split_decimal]
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [split_decimal,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0 < 10)]
      rw [Nat.div_eq_of_lt (hl 0 (by omega)), Nat.zero_add]
      exact ih l (fun j => f (j+1)) (by omega) (fun j hj => hl (j+1) (by omega))

private noncomputable def block (c s : ℕ) (p : ℕ[X]) : ℕ[X] := C c * (X^s * p)

private theorem block_coeff (c s j : ℕ) (p : ℕ[X]) :
    (block c s p).coeff j = c * (if s ≤ j then p.coeff (j-s) else 0) := by
  rw [block,coeff_C_mul,coeff_X_pow_mul']

theorem cube_coeff (u v j : ℕ) (t : ℕ[X]) (hu : 0 < u) (hv : u < v) (hj : j ≤ u+v) :
    ((1+X^u+X^v*t)^3).coeff j =
      (if j=0 then 1 else 0) + (if j=u then 3 else 0) +
      (if j=2*u then 3 else 0) + (if j=3*u then 1 else 0) +
      3*(if v≤j then t.coeff (j-v) else 0) +
      6*(if u+v≤j then t.coeff (j-(u+v)) else 0) := by
  have decomp : (1+X^u+X^v*t)^3 =
      (1 : ℕ[X]) + C 3*X^u + C 3*X^(2*u) + X^(3*u) +
      block 3 v t + block 6 (u+v) t + block 3 (2*u+v) t +
      block 3 (2*v) (t^2) + block 3 (u+2*v) (t^2) + block 1 (3*v) (t^3) := by
    simp only [block,pow_add,pow_mul',map_ofNat,map_one]
    ring
  rw [decomp]
  simp only [coeff_add,coeff_one,coeff_C_mul_X_pow,coeff_X_pow,block_coeff]
  simp [show ¬ 2*u+v ≤ j by omega,show ¬ 2*v ≤ j by omega,
    show ¬ u+2*v ≤ j by omega,show ¬ 3*v ≤ j by omega,eq_comm]

private theorem digit_eval (p : ℕ[X]) (k : ℕ) (h : ∀ j < k, p.coeff j < 10) :
    (p.eval 10 / 10^k) % 10 = p.coeff k % 10 := by
  let l := p.natDegree + k + 1
  rw [p.eval_eq_sum_range' (n:=l) (by dsimp [l]; omega) 10]
  exact digit_of_sum k l p.coeff (by dsimp [l]; omega) h

theorem three_nonzero (u v : ℕ) (t : ℕ[X]) (hu : 0 < u) (hv : u < v)
    (t0 : t.coeff 0 = 1) (bits : ∀ j, t.coeff j ≤ 1) :
    let p := (1+X^u+X^v*t)^3
    (p.eval 10 % 10 = 1) ∧ (p.eval 10 / 10^u % 10 = 3) ∧
    ∃ j, p.eval 10 / 10^j % 10 = 6 ∨ p.eval 10 / 10^j % 10 = 9 := by
  let p := (1+X^u+X^v*t)^3
  change p.eval 10 % 10 = 1 ∧ p.eval 10 / 10^u % 10 = 3 ∧ _
  have coeff (j : ℕ) (hj : j ≤ u+v) := cube_coeff u v j t hu hv hj
  have low (j : ℕ) (hj : j < u+v) : p.coeff j < 10 := by
    dsimp only [p]; rw [coeff j hj.le]
    simp only [if_neg (by omega : ¬ u+v≤j),mul_zero,add_zero]
    have b := bits (j-v)
    split_ifs <;> omega
  have dec (j : ℕ) (hj : j ≤ u+v) := digit_eval p j (fun i hi => low i (hi.trans_le hj))
  refine ⟨?_,?_,?_⟩
  · have h := dec 0 (by omega)
    simpa [p,coeff 0 (by omega),show 0 ≠ u by omega,show u ≠ 0 by omega, show v ≠ 0 by omega,
      show ¬ u + v ≤ 0 by omega] using h
  · rw [dec u (by omega)]
    dsimp only [p]
    rw [coeff u (by omega)]
    simp [show u ≠ 0 by omega,show u ≠ 2*u by omega,show u ≠ 3*u by omega,
      show ¬ v ≤ u by omega,show ¬ u+v ≤ u by omega]
  · by_cases h : v = 2*u
    · refine ⟨v,Or.inl ?_⟩
      rw [dec v (by omega)]
      dsimp only [p]
      rw [coeff v (by omega)]
      simp [show v ≠ 0 by omega,show v ≠ u by omega,h,
        show u ≠ 0 by omega,show 2*u ≠ u by omega,show 2*u ≠ 3*u by omega,show ¬ u+2*u ≤ 2*u by omega,t0]
    · refine ⟨u+v,?_⟩
      rw [dec (u+v) le_rfl]
      dsimp only [p]
      rw [coeff (u+v) le_rfl]
      have b := bits u
      simp [show u+v ≠ 0 by omega,show u+v ≠ u by omega,show u+v ≠ 2*u by omega,
        show u ≠ 0 by omega,show v ≠ 0 by omega,show u+v ≠ 3*u by omega,t0]
      rcases (show t.coeff u = 0 ∨ t.coeff u = 1 by omega) with hb | hb <;> norm_num [hb]

end ThreeDigitCubes
namespace ThreeDigitCubes
open Polynomial

private noncomputable def ofList : List ℕ → ℕ[X]
  | [] => 0
  | d::l => C d + X * ofList l

private theorem eval_list (l : List ℕ) : (ofList l).eval 10 = Nat.ofDigits 10 l := by
  induction l with
  | nil => simp [ofList]
  | cons d l ih => simp [ofList, Nat.ofDigits, ih]

private theorem coeff_list (l : List ℕ) (j : ℕ) : (ofList l).coeff j = l.getD j 0 := by
  induction l generalizing j with
  | nil => simp [ofList]
  | cons d l ih =>
    cases j <;> simp [ofList,coeff_C,coeff_X_mul,ih,List.getD]

private theorem split_list (l : List ℕ) (hl : ∀ d ∈ l, d ≤ 1) :
    ofList l = 0 ∨ ∃ k r, ofList l = X^k*(1+X*ofList r) ∧ ∀ d ∈ r, d ≤ 1 := by
  induction l with
  | nil => exact Or.inl rfl
  | cons d l ih =>
    have h := hl d (by simp)
    have ht : ∀ d ∈ l, d ≤ 1 := fun a ha => hl a (by simp [ha])
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst d
      rcases ih ht with hh | ⟨k,r,hr,bb⟩
      · left; simp [ofList,hh]
      · right; refine ⟨k+1,r,?_,bb⟩
        simp only [ofList,map_zero,zero_add,hr,pow_succ']; ring
    · have : d=1 := by omega
      subst d
      right; exact ⟨0,l,by simp [ofList],ht⟩

private theorem mem_decimal {n j d : ℕ} (h : n / 10^j % 10 = d) (hd : d ≠ 0) :
    d ∈ Nat.digits 10 n := by
  rw [← Nat.getD_digits n j (by decide : 2 ≤ 10)] at h
  by_cases hj : j < (Nat.digits 10 n).length
  · rw [List.getD_eq_getElem _ _ hj] at h
    exact h ▸ List.getElem_mem hj
  · rw [List.getD_eq_default _ _ (by omega)] at h
    exact (hd h.symm).elim

private theorem four_digits {n : ℕ} (hz : 0 ∈ Nat.digits 10 n)
    (h1 : n % 10 = 1) {i j : ℕ} (h3 : n / 10^i % 10 = 3)
    (hrest : n / 10^j % 10 = 6 ∨ n / 10^j % 10 = 9) :
    4 ≤ (Nat.digits 10 n).toFinset.card := by
  have h1' := mem_decimal (j:=0) (by simpa using h1) (by decide : 1 ≠ 0)
  have h3' := mem_decimal h3 (by decide)
  rcases hrest with h | h
  · have h6 := mem_decimal h (by decide)
    have hs : ({0,1,3,6} : Finset ℕ) ⊆ (Nat.digits 10 n).toFinset := by
      intro d hd
      simp only [Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> apply List.mem_toFinset.mpr <;> assumption
    exact (by decide : 4 ≤ ({0,1,3,6} : Finset ℕ).card).trans (Finset.card_le_card hs)
  · have h9 := mem_decimal h (by decide)
    have hs : ({0,1,3,9} : Finset ℕ) ⊆ (Nat.digits 10 n).toFinset := by
      intro d hd
      simp only [Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> apply List.mem_toFinset.mpr <;> assumption
    exact (by decide : 4 ≤ ({0,1,3,9} : Finset ℕ).card).trans (Finset.card_le_card hs)

theorem zero_present_binary (n : ℕ) (hh : ¬ 10 ∣ n)
    (bits : ∀ d ∈ Nat.digits 10 n, d ≤ 1) (hz : 0 ∈ Nat.digits 10 (n^3))
    (few : (Nat.digits 10 (n^3)).toFinset.card ≤ 3) :
    n = 1 ∨ ∃ k : ℕ, n = 10^k + 1 := by
  have hn : n ≠ 0 := fun h => hh (h ▸ dvd_zero 10)
  have hd := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn
  have hm : n%10 ≠ 0 := fun h => hh (Nat.dvd_of_mod_eq_zero h)
  have h1 : n%10=1 := by have := bits _ (hd ▸ List.mem_cons_self); omega
  rw [h1] at hd
  let l := Nat.digits 10 (n/10)
  have hb : ∀ d ∈ l, d ≤ 1 := fun d hd' => bits d (hd ▸ List.mem_cons_of_mem _ hd')
  have hn' : n = (1+X*ofList l).eval 10 := by
    calc n = Nat.ofDigits 10 (Nat.digits 10 n) := (Nat.ofDigits_digits _ _).symm
         _ = _ := by rw [hd]; simp [Nat.ofDigits,eval_list,l]
  rcases split_list l hb with h | ⟨i,r,hr,br⟩
  · left; simpa [h] using hn'
  rcases split_list r br with h | ⟨j,s,hs,bs⟩
  · right; refine ⟨i+1,?_⟩
    simpa [hr,h,pow_succ',add_comm] using hn'
  let t : ℕ[X] := 1+X*ofList s
  have hp : n = (1+X^(i+1)+X^(i+1+(j+1))*t).eval 10 := by
    rw [hn',hr,hs]
    congr 1
    simp only [t,pow_add,pow_one]
    ring
  have t0 : t.coeff 0=1 := by simp [t,coeff_X_mul]
  have tb : ∀ k, t.coeff k ≤ 1 := by
    intro k
    cases k with
    | zero => simp [t0]
    | succ k =>
      simp only [t,coeff_add,coeff_one,coeff_X_mul,coeff_list]
      by_cases hk : k < s.length
      · simpa [List.getElem?_eq_getElem hk] using bs _ (List.getElem_mem hk)
      · simp [List.getElem?_eq_none (by omega : s.length ≤ k)]
  have h := three_nonzero (i+1) (i+1+(j+1)) t (by omega) (by omega) t0 tb
  simp only [eval_pow,← hp] at h
  obtain ⟨ha,hb',k,hk⟩ := h
  exact False.elim (by have := four_digits hz ha hb' hk; omega)

end ThreeDigitCubes

/- The zero-free classification below is by @elvisguillen, from the two A202940 desk notes of November 30, 2026. -/
namespace BinaryDecimal

private def digit (n i : ℕ) := n / 10^i % 10
private def decimalSet (n : ℕ) := (Nat.digits 10 n).toFinset
private def lowSet (k n : ℕ) := (Finset.range k).image (digit n)

/-- Keep only prefixes whose cube already satisfies the restrictions in all its
known low positions. Positions above k never change the cube modulo 10^k. -/
private def fits (k n : ℕ) : Bool := decide (0 ∉ lowSet k (n^3) ∧ (lowSet k (n^3)).card ≤ 3)

private def candidates : ℕ → List ℕ
  | 0 => [0]
  | k+1 => ((candidates k).flatMap (fun x => [x,x+10^k])).filter (fits (k+1))

private theorem digit_via_mod (n i : ℕ) : digit n i = (n % 10^(i+1)) / 10^i := by
  rw [pow_succ, Nat.mod_mul, Nat.add_mul_div_left _ _ (by positivity)]
  simp [digit, Nat.div_eq_of_lt (Nat.mod_lt n (show 0 < 10^i by positivity))]

private theorem digit_congr {n m i k : ℕ} (h : n ≡ m [MOD 10^k]) (hi : i<k) :
    digit n i = digit m i := by
  rw [digit_via_mod, digit_via_mod]
  exact congrArg (fun x : ℕ => x / 10^i) (h.of_dvd (Nat.pow_dvd_pow 10 (show i+1≤k by omega)))

private theorem listed_digit {n i : ℕ} (hi : i < (Nat.digits 10 n).length) :
    digit n i ∈ decimalSet n := by
  change n / 10^i % 10 ∈ (Nat.digits 10 n).toFinset
  rw [← Nat.getD_digits n i (by decide : 2≤10), List.mem_toFinset, List.getD_eq_getElem?_getD]
  simp [List.getElem?_eq_getElem hi]

private theorem prefix_sound (n : ℕ) (bits : ∀ i, digit n i ≤ 1)
    (zero : 0 ∉ decimalSet (n^3)) (few : (decimalSet (n^3)).card ≤ 3) :
    ∀ k, k ≤ (Nat.digits 10 (n^3)).length → n % 10^k ∈ candidates k := by
  intro k
  induction k with
  | zero => simp [candidates, Nat.mod_one]
  | succ k ih =>
    intro hk
    have prev := ih (by omega)
    have spl : n % 10^(k+1) = n%10^k + 10^k*digit n k := by
      rw [pow_succ, Nat.mod_mul]; rfl
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_flatMap.mpr
      refine ⟨n%10^k,prev,?_⟩
      have hb := bits k
      rcases (show digit n k = 0 ∨ digit n k = 1 by omega) with h | h <;> simp [spl,h]
    · apply decide_eq_true
      have sub : lowSet (k+1) ((n % 10^(k+1))^3) ⊆ decimalSet (n^3) := by
        intro t ht
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
        have hlt := Finset.mem_range.mp hi
        rw [digit_congr ((Nat.mod_modEq n (10^(k+1))).pow 3) hlt]
        exact listed_digit (by omega)
      exact ⟨fun h => zero (sub h), (Finset.card_le_card sub).trans few⟩

end BinaryDecimal

namespace BinaryDecimal

/-- Every positive zero-one decimal root whose cube has at most three
distinct digits and has no zero belongs to this three-element set. -/
theorem zero_free_cubes {n : ℕ} (positive : 0<n)
    (binary : ∀ d ∈ Nat.digits 10 n, d≤1)
    (zero : 0 ∉ decimalSet (n^3)) (few : (decimalSet (n^3)).card ≤ 3) :
    n = 1 ∨ n = 11 ∨ n = 110011 := by
  have bits (i : ℕ) : digit n i ≤ 1 := by
    by_cases hi : i < (Nat.digits 10 n).length
    · exact binary _ (List.mem_toFinset.mp (listed_digit hi))
    · change n / 10^i % 10 ≤ 1
      rw [← Nat.getD_digits n i (by decide : 2≤10), List.getD_eq_getElem?_getD]
      simp [List.getElem?_eq_none (by omega : (Nat.digits 10 n).length ≤ i)]
  let k := (Nat.digits 10 (n^3)).length
  have small : k < 22 := by
    by_contra! h
    have impossible := prefix_sound n bits zero few 22 h
    have empty : candidates 22 = [] := by decide +kernel
    simp only [empty, List.not_mem_nil] at impossible
  have found := prefix_sound n bits zero few k (by rfl)
  have le_cube : n ≤ n^3 := by
    calc n = n*1 := by simp
         _ ≤ n*(n*n) := Nat.mul_le_mul_left n (Nat.mul_pos positive positive)
         _ = n^3 := by ring
  have size : n < 10^k := le_cube.trans_lt (Nat.lt_base_pow_length_digits (by decide : 1<10))
  rw [Nat.mod_eq_of_lt size] at found
  have final_table : ∀ l : Fin 22, (candidates l.val).all (fun t =>
      decide (0 < t → 0 ∉ decimalSet (t^3) → (decimalSet (t^3)).card ≤ 3 →
        t=1 ∨ t=11 ∨ t=110011)) = true := by decide +kernel
  have term := List.all_eq_true.mp (final_table ⟨k,small⟩) n found
  exact of_decide_eq_true term positive zero few

end BinaryDecimal

namespace OMA.R_oeis_a202940_R1_H2_R2

/-- Large roots with a nonbinary digit and a zero in the cube. -/
def H1 : Prop := ∀ n : ℕ, 3000000 < n → ¬ 10 ∣ n →
    (∃ d ∈ Nat.digits 10 n, 2 ≤ d) → 0 ∈ Nat.digits 10 (n^3) →
    4 ≤ (Nat.digits 10 (n^3)).toFinset.card

/-- Large roots with a nonbinary digit and a zero-free cube. -/
def H2 : Prop := ∀ n : ℕ, 3000000 < n → ¬ 10 ∣ n →
    (∃ d ∈ Nat.digits 10 n, 2 ≤ d) → 0 ∉ Nat.digits 10 (n^3) →
    4 ≤ (Nat.digits 10 (n^3)).toFinset.card

theorem main : H1 → H2 → OMA.R_oeis_a202940_R1.H2 := by
  intro h1 h2 n hn h10 few
  by_cases hb : ∀ d ∈ Nat.digits 10 n, d ≤ 1
  · by_cases hz : 0 ∈ Nat.digits 10 (n^3)
    · obtain he | he := ThreeDigitCubes.zero_present_binary n h10 hb hz few
      · omega
      · exact Or.inr he
    · have h := BinaryDecimal.zero_free_cubes (by omega : 0 < n) hb (by simpa [BinaryDecimal.decimalSet] using hz) few
      omega
  · push Not at hb
    obtain ⟨d,hd,hbig⟩ := hb
    have he : ∃ d ∈ Nat.digits 10 n, 2 ≤ d := ⟨d,hd,hbig⟩
    by_cases hz : 0 ∈ Nat.digits 10 (n^3)
    · have := h1 n hn h10 he hz; omega
    · have := h2 n hn h10 he hz; omega

end OMA.R_oeis_a202940_R1_H2_R2
