import OMAReductions.R_Green7_green_7_variants_positive_density_R1
import Mathlib

/-! # Expansion of differences of Ulam prefixes

We work in the cyclic group of order the last term, which need not be
prime. Additive generation forces every nonzero frequency to leave the
right half-plane. This yields an expansion inequality by orthogonality.
For comparison, Green and Ruzsa, https://arxiv.org/abs/math/0403338,
use polynomial growth and large Fourier coefficients for rectification.
Here the expansion of S by A-A contradicts the polynomial growth of
boxes of translates unless the ambient group has size O_K(|A|).
Only generation by earlier sums, the two seeds and strict increase enter
the Ulam argument. The existence of prefixes with bounded doubling is open.
-/
-- Credit: @kumagi

namespace OMA.R_Green7_green_7_variants_positive_density_R1_H2_R2

open Finset Erdos342
open scoped Pointwise ComplexConjugate

variable {N : ℕ} [NeZero N]

def H1 : Prop := ∀ K : ℕ, 1 ≤ K → ∃ C : ℕ, 1 ≤ C ∧
    ∀ N : ℕ, ∀ [NeZero N], ∀ A : Finset (ZMod N), 0 ∈ A →
      (∀ k : ZMod N, k ≠ 0 → ∃ a ∈ A, (ZMod.stdAddChar (a*k)).re ≤ 0) →
      #(A + A) ≤ K * #A → N ≤ C * #A

def H2 : Prop := ∀ a : ℕ → ℕ, IsUlamSequence a → ∃ K : ℕ, 1 ≤ K ∧
    ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
      let P := (range (n+1)).image a;
      #(P + P) ≤ K * (n+1)

private lemma unit (x : ZMod N) : ‖ZMod.stdAddChar x‖ = 1 := by
  exact Circle.norm_coe _

private lemma orth (x : ZMod N) :
    ∑ k : ZMod N, ZMod.stdAddChar (x*k) = if x = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

private lemma loss (x : ZMod N) :
    ‖ZMod.stdAddChar x - 1‖ ^ 2 = 2 * (1 - (ZMod.stdAddChar x).re) := by
  have h := Complex.normSq_eq_norm_sq (ZMod.stdAddChar x)
  rw [unit, Complex.normSq_apply] at h
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linarith

private lemma loss_pos (x : ZMod N) : 0 ≤ 1 - (ZMod.stdAddChar x).re := by
  linarith [loss x, sq_nonneg ‖ZMod.stdAddChar x - 1‖]

/-- For a nonzero frequency the first imaginary part is either nonzero,
or the character is already outside the right half-plane. Multiplying
two points on the same open side preserves the sign of the imaginary
part while both real parts are positive. -/
theorem excursion {a : ℕ → ℕ} (ha : IsUlamSequence a) (n : ℕ)
    (he : a n = N) (k : ZMod N) (hk : k ≠ 0) :
    ∃ i ≤ n, (ZMod.stdAddChar ((a i : ZMod N)*k)).re ≤ 0 := by
  by_contra! h
  let f (i : ℕ) := ZMod.stdAddChar ((a i : ZMod N)*k)
  have h0 : f 0 = ZMod.stdAddChar k := by simp [f, ha.1]
  have hne : (f 0).im ≠ 0 := by
    intro hi
    have hu : ‖f 0‖ = 1 := unit _
    have pos : 0 < (f 0).re := h _ (Nat.zero_le _)
    have len := Complex.normSq_eq_norm_sq (f 0)
    rw [Complex.normSq_apply, hu, hi] at len
    have e : f 0 = 1 := by
      apply Complex.ext
      · simp only [Complex.one_re]; nlinarith
      · exact hi
    rw [h0, ← (ZMod.stdAddChar (N := N)).map_zero_eq_one] at e
    exact hk (ZMod.injective_stdAddChar e)
  have pair (i : ℕ) (hi : 0 < i) : ∃ j < i, ∃ l < i, f i = f j * f l := by
    by_cases h1 : i = 1
    · subst i
      refine ⟨0, by decide, 0, by decide, ?_⟩
      unfold f
      rw [ha.2.1, ha.1, ← ZMod.stdAddChar.map_add_eq_mul, Nat.cast_one, Nat.cast_ofNat]
      ring_nf
    obtain ⟨⟨j,l⟩, ⟨hjl,hl,eq⟩, _⟩ := (ha.2.2 i (by omega)).2.1
    refine ⟨j, lt_trans hjl hl, l, hl, ?_⟩
    change a i = a j + a l at eq
    simp only [f, eq, Nat.cast_add, add_mul, ZMod.stdAddChar.map_add_eq_mul]
  have same (i : ℕ) (hi : i ≤ n) : 0 < (f i).im * (f 0).im := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases e : i = 0
      · rw [e]; exact mul_self_pos.mpr hne
      obtain ⟨j,hj,l,hl,prod⟩ := pair i (by omega)
      rw [prod, Complex.mul_im, add_mul, mul_assoc, mul_right_comm (f j).im]
      exact add_pos (mul_pos (h j (by omega)) (ih l hl (by omega)))
        (mul_pos (ih j hj (by omega)) (h l (by omega)))
  have bad := same n le_rfl
  simp [f, he] at bad

private lemma translated_loss (A : Finset (ZMod N)) (a k : ZMod N) (ha : a ∈ A) :
    ∑ b ∈ A, (1 - (ZMod.stdAddChar ((a-b)*k)).re) ≤
      ∑ d ∈ A-A, (1 - (ZMod.stdAddChar (d*k)).re) := by
  have inj : Set.InjOn (fun b => a-b) (A : Set (ZMod N)) := by
    intro x _ y _ h
    exact sub_right_injective h
  rw [← sum_image (f := fun d => 1 - (ZMod.stdAddChar (d*k)).re) inj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => loss_pos _)
  intro d hd
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
  exact mem_sub.mpr ⟨a,ha,b,hb,rfl⟩

theorem gap (A : Finset (ZMod N)) (zero : 0 ∈ A) (k : ZMod N)
    (h : ∃ a ∈ A, (ZMod.stdAddChar (a*k)).re ≤ 0) :
    (#A : ℝ) ≤ 4 * ∑ d ∈ A-A, (1 - (ZMod.stdAddChar (d*k)).re) := by
  obtain ⟨a,ha,hneg⟩ := h
  have each (b : ZMod N) :
      (1 : ℝ) ≤ 2 * ((1 - (ZMod.stdAddChar ((a-b)*k)).re) +
        (1 - (ZMod.stdAddChar ((0-b)*k)).re)) := by
    let x := (a-b)*k
    let y := (0-b)*k
    have he : ZMod.stdAddChar x - ZMod.stdAddChar y =
        (ZMod.stdAddChar (a*k) - 1) * ZMod.stdAddChar y := by
      rw [sub_mul, one_mul, ← ZMod.stdAddChar.map_add_eq_mul]
      rw [show a*k + y = x by unfold x y; ring]
    have tri := norm_sub_le_norm_sub_add_norm_sub (ZMod.stdAddChar x) 1 (ZMod.stdAddChar y)
    rw [he, norm_mul, unit, mul_one, norm_sub_rev (1 : ℂ)] at tri
    have sq := pow_le_pow_left₀ (norm_nonneg _) tri 2
    change 1 ≤ 2 * ((1 - (ZMod.stdAddChar x).re) + (1 - (ZMod.stdAddChar y).re))
    nlinarith [loss x, loss y, loss (a*k),
      sq_nonneg (‖ZMod.stdAddChar x - 1‖ - ‖ZMod.stdAddChar y - 1‖)]
  have s := sum_le_sum (s := A) (fun b _ => each b)
  rw [sum_const, nsmul_eq_mul, mul_one, ← mul_sum, sum_add_distrib] at s
  linarith [translated_loss A a k ha, translated_loss A 0 k zero]

private lemma corr (S : Finset (ZMod N)) (d : ZMod N) :
    let W (k : ZMod N) := Complex.normSq (∑ x ∈ S, ZMod.stdAddChar (x*k))
    ∑ k : ZMod N, W k * (ZMod.stdAddChar (d*k)).re =
      (N : ℝ) * #(S.filter fun x => d + x ∈ S) := by
  intro W
  have expand (k : ZMod N) : (W k : ℂ) * ZMod.stdAddChar (d*k) =
      ∑ x ∈ S, ∑ y ∈ S, ZMod.stdAddChar ((d+x-y)*k) := by
    unfold W
    rw [← Complex.mul_conj, map_sum, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [sub_eq_add_neg, add_mul, add_mul, neg_mul,
      ZMod.stdAddChar.map_add_eq_mul, ZMod.stdAddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj (K := ℂ) (G := ZMod N) ZMod.stdAddChar]
    ring
  have total : (∑ k, (W k : ℂ) * ZMod.stdAddChar (d*k)) =
      (N : ℂ) * #(S.filter fun x => d + x ∈ S) := by
    simp_rw [expand]
    rw [sum_comm]
    simp_rw [show ∀ x : ZMod N, (∑ k, ∑ y ∈ S, ZMod.stdAddChar ((d+x-y)*k)) =
        if d+x ∈ S then (N : ℂ) else 0 from fun x => by
      rw [sum_comm]
      simp_rw [orth, sub_eq_zero]
      exact sum_ite_eq S (d+x) (fun _ => (N : ℂ))]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  simpa [Complex.re_sum] using congrArg Complex.re total

omit [NeZero N] in
private lemma boundary (S D : Finset (ZMod N)) (d : ZMod N) (hd : d ∈ D)
    (hz : 0 ∈ D) : #S ≤ #(S.filter fun x => d + x ∈ S) + (#(D + S) - #S) := by
  let T := S.filter fun x => d + x ∉ S
  have sub : S ∪ T.image (d + ·) ⊆ D + S := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_add.mpr ⟨0, hz, x, h, zero_add x⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact mem_add.mpr ⟨d,hd,y,(mem_filter.mp hy).1,rfl⟩
  have dis : Disjoint S (T.image (d + ·)) := by
    apply disjoint_left.mpr
    rintro x hx hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hy).2 hx
  have e := card_le_card sub
  rw [card_union_of_disjoint dis, card_image_of_injective _ (add_right_injective d)] at e
  have h : #(S.filter fun x => d+x ∈ S) + #T = #S := card_filter_add_card_filter_not _
  omega

/-- Expansion in a cyclic group with a right-half-plane obstruction
at every nonzero frequency. No primality assumption on N. -/
theorem expansion (A S : Finset (ZMod N)) (h0 : 0 ∈ A)
    (h : ∀ k : ZMod N, k ≠ 0 → ∃ a ∈ A, (ZMod.stdAddChar (a*k)).re ≤ 0)
    (hs : 2 * #S ≤ N) :
    #A * #S ≤ 8 * #(A-A) * (#((A-A) + S) - #S) := by
  let D := A-A
  have zero : 0 ∈ D := mem_sub.mpr ⟨0,h0,0,h0,sub_self _⟩
  let W (k : ZMod N) := Complex.normSq (∑ x ∈ S, ZMod.stdAddChar (x*k))
  let L (k d : ZMod N) := 1 - (ZMod.stdAddChar (d*k)).re
  have tot : ∑ k, W k = (N : ℝ) * #S := by simpa [W] using corr S 0
  have nonneg (k : ZMod N) : 0 ≤ W k := Complex.normSq_nonneg _
  have w0 : W 0 = (#S : ℝ)^2 := by simp [W, Complex.normSq_eq_norm_sq]
  let b := #(D + S) - #S
  have upper (d : ZMod N) (hd : d ∈ D) :
      ∑ k, W k * L k d ≤ (N : ℝ) * b := by
    have bd : (#S : ℝ) ≤ #(S.filter fun x => d + x ∈ S) + (b : ℝ) := by
      exact_mod_cast boundary S D d hd zero
    simp only [L, mul_sub, mul_one, sum_sub_distrib, tot]
    have ct : ∑ k, W k * (ZMod.stdAddChar (d*k)).re =
        (N : ℝ) * #(S.filter fun x => d+x ∈ S) := corr S d
    rw [ct]
    nlinarith
  have up : ∑ k, W k * (∑ d ∈ D, L k d) ≤ (#D : ℝ) * ((N : ℝ) * b) := by
    simp only [Finset.mul_sum]
    rw [sum_comm]
    simpa using sum_le_sum upper
  have low (k : ZMod N) (_ : k ∈ univ) :
      (#A : ℝ) * (W k - (if k = 0 then W 0 else 0)) ≤
        4 * (W k * ∑ d ∈ D, L k d) := by
    by_cases e : k = 0
    · simp [e, L]
    rw [if_neg e, sub_zero, mul_comm]
    have g : (#A : ℝ) ≤ 4 * ∑ d ∈ D, L k d := gap A h0 k (h k e)
    linarith [mul_le_mul_of_nonneg_left g (nonneg k)]
  have lo := sum_le_sum low
  rw [← Finset.mul_sum, sum_sub_distrib, tot, sum_ite_eq', if_pos (mem_univ _),
    w0, ← Finset.mul_sum] at lo
  have hs' : 2 * (#S : ℝ) ≤ N := by exact_mod_cast hs
  have half : (N : ℝ) * #S ≤ 2 * (N * (#S : ℝ) - (#S : ℝ)^2) := by nlinarith
  have n : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have res : (#A : ℝ) * #S ≤ 8 * (#D : ℝ) * b := by
    apply le_of_mul_le_mul_left _ n
    linarith [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) #A)]
  exact_mod_cast res

open scoped NNRat

omit [NeZero N] in
private lemma control (A : Finset (ZMod N)) (hA : A.Nonempty) (K : ℕ)
    (hk : #(A + A) ≤ K * #A) :
    #(A-A) ≤ K^2 * #A ∧
    ∃ T : Finset (ZMod N), #T ≤ K^5 ∧ (A-A)+(A-A) ⊆ T+(A-A) := by
    have bound (i j : ℕ) : #(i • A - j • A) ≤ K^(i+j) * #A := by
      have h : (#(A+A) : ℚ≥0) / #A ≤ K := by
        apply (div_le_iff₀ (by positivity)).mpr
        exact_mod_cast hk
      have r := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA A i j
      have b : (#(i • A - j • A) : ℚ≥0) ≤ (K : ℚ≥0)^(i+j) * #A :=
        le_trans r (by gcongr)
      exact_mod_cast b
    constructor
    · simpa using bound 1 1
    · have e : (A-A)+(A-A)+A = 3 • A - 2 • A := by
        rw [show 3 = 2+1 from rfl, succ_nsmul, two_nsmul]
        simp only [sub_eq_add_neg, neg_add_rev]
        ac_rfl
      have z : (#((A-A)+(A-A)+A) : ℝ) ≤ (K^5 : ℕ) * (#A : ℝ) := by
        rw [e]
        exact_mod_cast bound 3 2
      obtain ⟨T,_,ht,sub⟩ := ruzsa_covering_add hA z
      exact ⟨T, by exact_mod_cast ht, sub⟩

omit [NeZero N] in
/-- Bounded coefficient sums in T form polynomially many translates.
Increasing the coefficient budget by one absorbs addition by D. -/
private lemma boxes (D T : Finset (ZMod N)) (sub : D + D ⊆ T + D) :
    ∃ S : ℕ → Finset (ZMod N), D ⊆ S 0 ∧
      ∀ i, D + S i ⊆ S (i+1) ∧ #(S i) ≤ (i+1)^#T * #D := by
  let eval (i : ℕ) (f : T → Fin (i+1)) := ∑ t : T, (f t).val • t.val
  let P (i : ℕ) := univ.image (eval i)
  refine ⟨fun i => P i + D, ?_, fun i => ⟨?_, ?_⟩⟩
  · intro d hd
    have zero : (0 : ZMod N) ∈ P 0 := mem_image.mpr
      ⟨fun _ => 0, mem_univ _, by simp [eval]⟩
    exact mem_add.mpr ⟨0,zero,d,hd,zero_add d⟩
  · intro x hx
    obtain ⟨d,hd,y,hy,rfl⟩ := mem_add.mp hx
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_add.mp hy
    obtain ⟨f,_,rfl⟩ := mem_image.mp hp
    obtain ⟨t,ht,u,hu,eq⟩ := mem_add.mp (sub (mem_add.mpr ⟨d,hd,q,hq,rfl⟩))
    let a : T := ⟨t,ht⟩
    let g (z : T) : Fin (i+1+1) :=
      ⟨(f z).val + (if z = a then 1 else 0), by have := (f z).isLt; split <;> omega⟩
    have shift : eval (i+1) g = eval i f + t := by
      simp only [eval, g, add_smul, sum_add_distrib, ite_smul, one_smul, zero_smul]
      simp [a]
    refine mem_add.mpr ⟨_, mem_image.mpr ⟨g, mem_univ _, rfl⟩, u, hu, ?_⟩
    rw [shift, add_assoc, eq]
    ac_rfl
  · apply card_add_le.trans
    apply Nat.mul_le_mul_right
    exact card_image_le.trans (by simp)

private lemma crossover (M p : ℕ) (hM : 0 < M) :
    ∃ m : ℕ, ((m+1 : ℕ) : ℝ)^p < (1 + 1/(M : ℝ))^m := by
  let r := 1 + 1/(M : ℝ)
  have hr : 1 < r := by unfold r; exact lt_add_of_pos_right _ (by positivity)
  have hr' : 0 < r := by linarith
  have ev := (tendsto_pow_const_div_const_pow_of_one_lt p hr).eventually
    (gt_mem_nhds (show 0 < 1/r by positivity))
  obtain ⟨n,hn,lo⟩ := (ev.and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  change ((m+1 : ℕ) : ℝ)^p / r^(m+1) < 1/r at hn
  rw [div_lt_div_iff₀ (by positivity) hr', pow_succ, one_mul] at hn
  exact ⟨m, lt_of_mul_lt_mul_right hn hr'.le⟩

/-- The expansion lower bound compounds exponentially, whereas the
control set from Ruzsa covering gives a fixed-degree polynomial upper bound. -/
theorem bounded : H1 := by
  intro K hK
  let M := 8 * K^2
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨m, hm⟩ := crossover M (K^5) hM
  let C := 2 * ((m+1)^(K^5) * K^2)
  refine ⟨C, Nat.one_le_iff_ne_zero.mpr (by unfold C; positivity), ?_⟩
  intro N _ A zero h hk
  have hA : A.Nonempty := ⟨0,zero⟩
  obtain ⟨diff, T, ht, sub⟩ := control A hA K hk
  let D := A-A
  have d0 : 0 ∈ D := mem_sub.mpr ⟨0,zero,0,zero,sub_self _⟩
  have dpos : 0 < #D := card_pos.mpr ⟨0,d0⟩
  obtain ⟨S, init, step⟩ := boxes D T sub
  by_contra! bad
  have small (i : ℕ) (hi : i ≤ m) : 2 * #(S i) ≤ N := by
    apply le_trans _ bad.le
    calc
      _ ≤ 2 * ((i+1)^#T * #D) := Nat.mul_le_mul_left _ (step i).2
      _ ≤ 2 * ((m+1)^(K^5) * (K^2 * #A)) := by
        change #D ≤ K^2 * #A at diff
        gcongr; omega
      _ = C * #A := by unfold C; ring
  have growth (i : ℕ) (hi : i ≤ m) : #(S i) ≤ M * (#(S (i+1)) - #(S i)) := by
    apply le_of_mul_le_mul_left _ (card_pos.mpr hA)
    have up : #D ≤ K^2 * #A := diff
    calc
      _ ≤ 8 * #D * (#(D + S i) - #(S i)) := expansion A _ zero h (small i hi)
      _ ≤ 8 * (K^2 * #A) * (#(S (i+1)) - #(S i)) := by
        have le := card_le_card (step i).1
        gcongr
      _ = _ := by unfold M; ring
  have big (i : ℕ) (hi : i ≤ m) :
      (1 + 1/(M : ℝ))^i * #D ≤ (#(S i) : ℝ) := by
    induction i with
    | zero => simpa using (show (#D : ℝ) ≤ #(S 0) by exact_mod_cast card_le_card init)
    | succ i ih =>
      have inc : #(S i) ≤ #(S (i+1)) := by
        apply card_le_card
        intro x hx
        exact (step i).1 (mem_add.mpr ⟨0,d0,x,hx,zero_add _⟩)
      have r : (#(S i) : ℝ) ≤ M * ((#(S (i+1)) : ℝ) - #(S i)) := by
        rw [← Nat.cast_sub inc]
        exact_mod_cast growth i (by omega)
      rw [pow_succ', mul_assoc]
      apply (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity : 0 ≤ 1 + 1/(M : ℝ))).trans
      rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      rwa [mul_comm ((#(S (i+1)) : ℝ) - _)]
  have up : (#(S m) : ℝ) ≤ ((m+1 : ℕ) : ℝ)^(K^5) * (#D : ℝ) := by
    exact_mod_cast (step m).2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ht))
  exact (mul_lt_mul_of_pos_right hm (show (0 : ℝ) < #D by positivity)).not_ge
    ((big m le_rfl).trans up)

-- Strict monotonicity follows directly from the defining greedy inequalities.
private lemma inc {a : ℕ → ℕ} (ha : IsUlamSequence a) : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  rintro (_ | n)
  · simp [ha.1,ha.2.1]
  · exact (ha.2.2 (n+2) (by omega)).1

private lemma count {a : ℕ → ℕ} (ha : IsUlamSequence a)
    (n : ℕ) : (Set.range a ∩ Set.Iio (a n + 1)).ncard = n+1 := by
  have eq : Set.range a ∩ Set.Iio (a n + 1) = (↑((range (n+1)).image a) : Set ℕ) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Iio, mem_coe, mem_image, mem_range]
    constructor
    · rintro ⟨⟨i,rfl⟩, hi⟩
      exact ⟨i, Nat.lt_succ_of_le ((inc ha).le_iff_le.mp (Nat.le_of_lt_succ hi)), rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩, Nat.lt_succ_of_le ((inc ha).monotone (Nat.le_of_lt_succ hi))⟩
  rw [eq, Set.ncard_coe_finset, card_image_of_injective _ (inc ha).injective, card_range]

omit [NeZero N] in
private lemma size {a : ℕ → ℕ} (ha : IsUlamSequence a) (n : ℕ) (he : a n = N) :
    #(((range (n+1)).image a).image (Nat.castRingHom (ZMod N))) = n+1 := by
  have pos (i : ℕ) : 0 < a i := lt_of_lt_of_le (by rw [ha.1]; decide)
    ((inc ha).monotone (Nat.zero_le i))
  have inj : Set.InjOn (fun i => (a i : ZMod N)) (↑(range (n+1)) : Set ℕ) := by
    intro i hi j hj h
    have li : i < n + 1 := mem_range.mp hi
    have lj : j < n + 1 := mem_range.mp hj
    have ei (t : ℕ) (ht : t < n) : (a t : ZMod N).val = a t :=
      ZMod.val_natCast_of_lt ((inc ha ht).trans_eq he)
    have neq (t : ℕ) (ht : t < n) : (a t : ZMod N) ≠ (a n : ZMod N) := by
      intro eq
      have bad := ei t ht
      rw [eq, he, ZMod.natCast_self, ZMod.val_zero] at bad
      exact (pos t).ne bad
    change (a i : ZMod N) = (a j : ZMod N) at h
    rcases (Nat.le_of_lt_succ li).eq_or_lt with rfl | hi'
    · exact (Nat.le_of_lt_succ lj).eq_or_lt.resolve_right (fun hj' => neq j hj' h.symm) |>.symm
    rcases (Nat.le_of_lt_succ lj).eq_or_lt with rfl | hj'
    · exact (neq i hi' h).elim
    exact (inc ha).injective ((ei i hi').symm.trans ((congrArg ZMod.val h).trans (ei j hj')))
  rw [image_image]
  change #((range (n+1)).image (fun i => (a i : ZMod N))) = n+1
  rw [card_image_of_injOn inj, card_range]

theorem main : H1 → H2 → OMA.R_Green7_green_7_variants_positive_density_R1.H2 := by
  intro growth doubling a ha
  obtain ⟨K, hK, good⟩ := doubling a ha
  obtain ⟨C, hC, h⟩ := growth K hK
  refine ⟨C+1, by omega, fun B => ?_⟩
  obtain ⟨n, hn, dbl⟩ := good (B+1)
  have big : n ≤ a n := (inc ha).id_le n
  have : NeZero (a n) := ⟨by omega⟩
  let P := (range (n+1)).image a
  let A := P.image (Nat.castRingHom (ZMod (a n)))
  have card : #A = n+1 := size ha n rfl
  have belongs (i : ℕ) (hi : i ≤ n) : (a i : ZMod (a n)) ∈ A :=
    mem_image.mpr ⟨a i, mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩, rfl⟩
  have zero : 0 ∈ A := by simpa using belongs n le_rfl
  have bd : #(A+A) ≤ K * #A := by
    rw [card]
    unfold A
    rw [← image_add]
    exact card_image_le.trans dbl
  have upper := h (a n) A zero (fun k hk => by
    obtain ⟨i,hi,he⟩ := excursion ha n rfl k hk
    exact ⟨_, belongs i hi, he⟩) bd
  refine ⟨a n + 1, by omega, by omega, ?_⟩
  rw [count ha, add_mul, one_mul]
  rw [card] at upper
  omega

/-- The doubling test is necessary too. Use the prefix ending just
before the cutoff in a frequent density estimate. -/
theorem criterion :
    OMA.R_Green7_green_7_variants_positive_density_R1.H2 ↔ H2 := by
  refine ⟨?_, main bounded⟩
  intro dense a ha
  obtain ⟨m, hm, freq⟩ := dense a ha
  refine ⟨2*m, by omega, fun B => ?_⟩
  obtain ⟨N, high, _, density⟩ := freq (a B + 1)
  have ex : ∃ i : ℕ, N ≤ a i := ⟨N,(inc ha).id_le N⟩
  let j := Nat.find ex
  have first : N ≤ a j := Nat.find_spec ex
  have bj : B < j := (inc ha).lt_iff_lt.mp (by omega)
  let n := j - 1
  have last : a n < N := lt_of_not_ge (Nat.find_min ex (show n < j by omega))
  have eq : Set.range a ∩ Set.Iio N = Set.range a ∩ Set.Iio (a n + 1) := by
    ext x
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      change a i < N at hi
      have hij : i < j := (inc ha).lt_iff_lt.mp (hi.trans_le first)
      exact ⟨⟨i,rfl⟩, show a i < a n + 1 from
        Nat.lt_succ_of_le ((inc ha).monotone (by omega))⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨hx, lt_of_lt_of_le (show x < a n + 1 from hx') last⟩
  rw [eq, count ha] at density
  refine ⟨n, by omega, ?_⟩
  let P := (range (n+1)).image a
  have small (x : ℕ) (hx : x ∈ P) : x < N := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact ((inc ha).monotone (Nat.le_of_lt_succ (mem_range.mp hi))).trans_lt last
  have sub : P+P ⊆ range (2*N) := by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx
    exact mem_range.mpr (by have := small y hy; have := small z hz; omega)
  apply (card_le_card sub).trans
  rw [card_range, mul_assoc]
  exact Nat.mul_le_mul_left _ density

end OMA.R_Green7_green_7_variants_positive_density_R1_H2_R2
