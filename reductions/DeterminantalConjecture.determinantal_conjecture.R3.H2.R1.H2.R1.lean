import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R3_H2_R1
import Mathlib

/-
# A quantitative test for the determinantal conjecture

-- Credit: @iKzN with OpenAI Codex
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403392
-- Source: https://hexagonmath.org/pdf/2612.05896v1
-- Source: https://arxiv.org/abs/2612.28466

We use the classical signed permutation weights and their binary
incidences. H1 expresses nonnegativity directly by masking entries.
A binary expansion proves that discarding imaginary parts preserves
the determinant in the rank-two setting of the parent.

The test uses the real signed weights W of this particular unitary.
Let N be their total negative mass. In every binary partition of the
rows there must be permutations of opposite signs taking the partition
to the same column partition, with a gap drop of at least d/N from the
negative to the positive term. The condition also holds with the roles
of rows and columns exchanged. No division at N = 0 is needed.

H2 retains all parent conditions, including all contact equations.
The test is necessary and does not settle the conjecture.
-/

open Matrix Finset
namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R3_H2_R1_H2_R1

-- A nonnegative total on each fiber forces a strict inversion somewhere.
private lemma inversion {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (F : α → β) (W q : α → ℝ)
    (ht : ∑ i, W i = 1)
    (hf : ∀ b, 0 ≤ ∑ i ∈ univ.filter (fun i => F i = b), W i)
    {d : ℝ} (hd : ∑ i, W i * q i < d) (hq : ∀ i, 0 < W i → d ≤ q i) :
    ∃ i j, F i = F j ∧ W i < 0 ∧ 0 < W j ∧ q j < q i := by
  by_contra no
  have bound (b : β) :
      0 ≤ ∑ i ∈ univ.filter (fun i => F i = b), W i * (q i - d) := by
    let B := univ.filter fun i => F i = b
    change 0 ≤ ∑ i ∈ B, W i * (q i - d)
    by_cases h : (B.filter fun i => W i < 0).Nonempty
    · obtain ⟨k, hk, hmax⟩ := exists_max_image _ q h
      obtain ⟨hb,hw⟩ := mem_filter.mp hk
      calc
        0 ≤ (∑ i ∈ B, W i) * (max d (q k) - d) :=
          mul_nonneg (hf b) (sub_nonneg.mpr (le_max_left _ _))
        _ ≤ _ := by
          rw [sum_mul]
          apply sum_le_sum
          intro i hi
          rcases lt_trichotomy (W i) 0 with hn | he | hp
          · exact mul_le_mul_of_nonpos_left
              (sub_le_sub_right ((hmax i (mem_filter.mpr ⟨hi,hn⟩)).trans (le_max_right _ _)) _) hn.le
          · rw [he, zero_mul, zero_mul]
          · apply mul_le_mul_of_nonneg_left _ hp.le
            apply sub_le_sub_right
            refine max_le (hq i hp) ?_
            exact le_of_not_gt fun hlt => no ⟨k,i,(mem_filter.mp hb).2.trans
              (mem_filter.mp hi).2.symm,hw,hp,hlt⟩
    · refine sum_nonneg fun i hi => ?_
      have hw : 0 ≤ W i := le_of_not_gt fun hn => h ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
      rcases hw.eq_or_lt with he | hp
      · rw [← he, zero_mul]
      · exact mul_nonneg hw (sub_nonneg.mpr (hq i hp))
  have h := sum_nonneg (s := univ) (fun b _ => bound b)
  rw [sum_fiberwise] at h
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, ht] at h
  linarith

-- Charge the largest allowed drop to the entire negative mass.
private lemma obstruction {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (F : α → β) (W q : α → ℝ)
    (ht : ∑ i, W i = 1) (hz : ∑ i, W i * q i = 0)
    (hf : ∀ b, 0 ≤ ∑ i ∈ univ.filter (fun i => F i = b), W i)
    {d : ℝ} (hd : 0 < d) (hq : ∀ i, d ≤ q i) :
    ∃ i j, F i = F j ∧ W i < 0 ∧ 0 < W j ∧
      d ≤ (∑ k, max 0 (-W k)) * (q i - q j) := by
  classical
  let B := (univ : Finset (α × α)).filter fun p =>
    F p.1 = F p.2 ∧ W p.1 < 0 ∧ 0 < W p.2
  obtain ⟨i,j,h,hn,hp,_⟩ :=
    inversion F W q ht hf (hz.trans_lt hd) (fun i _ => hq i)
  have he : B.Nonempty := ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h,hn,hp⟩⟩
  obtain ⟨p,hp',hmax⟩ := exists_max_image B (fun p => q p.1 - q p.2) he
  obtain ⟨heq,h₁,h₂⟩ := (mem_filter.mp hp').2
  refine ⟨p.1,p.2,heq,h₁,h₂,?_⟩
  let t := q p.1 - q p.2
  by_contra! hbad
  let z (k : α) := if W k < 0 then q k - t else q k
  have low : (∑ k, W k * z k) < d := by
    have eq (k : α) : W k * z k = W k * q k + max 0 (-W k) * t := by
      by_cases hw : W k < 0
      · rw [show z k = q k - t from if_pos hw, max_eq_right (neg_nonneg.mpr hw.le)]
        ring
      · rw [show z k = q k from if_neg hw, max_eq_left (neg_nonpos.mpr (le_of_not_gt hw))]
        ring
    simp only [eq, sum_add_distrib, ← sum_mul, hz, zero_add]
    exact hbad
  obtain ⟨u,v,hh,hu,hv,lt⟩ :=
    inversion F W z ht hf low (fun k hk => by simpa [z, not_lt.mpr hk.le] using hq k)
  have le : q u - q v ≤ t := hmax (u,v) (mem_filter.mpr ⟨mem_univ _,hh,hu,hv⟩)
  simp only [z, if_pos hu, if_neg (not_lt.mpr hv.le)] at lt
  linarith

variable {n : Type} [Fintype n] [DecidableEq n]

private lemma expansion (U : unitary (Matrix n n ℂ)) (T : n → n → ℂ) :
    (Matrix.of fun i j => U.val i j * T i j).det * (star U.val).det =
      ∑ σ : Equiv.Perm n, ((star U.val).det *
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, U.val i (σ i))) * ∏ i, T i (σ i) := by
  rw [← det_transpose, det_apply', mul_comm _ (star U.val).det]
  simp only [transpose_apply, of_apply, prod_mul_distrib, mul_sum, mul_assoc]

private lemma fiber (U : unitary (Matrix n n ℂ)) (f g : n → Bool) :
    (Matrix.of fun i j => if f i = g j then U.val i j else 0).det * (star U.val).det =
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm n => g ∘ σ = f),
        (star U.val).det * (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, U.val i (σ i)) := by
  rw [← det_transpose, det_apply', mul_comm _ (star U.val).det, mul_sum, sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply, of_apply]
  by_cases h : g ∘ σ = f
  · rw [if_pos h]
    simp [← h, Function.comp_apply]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, f i ≠ g (σ i) := by
      by_contra! h'
      exact h (funext fun i => (h' i).symm)
    rw [prod_eq_zero (mem_univ i) (if_neg hi), mul_zero, mul_zero]

omit [Fintype n] [DecidableEq n] in
private lemma left_match (σ : Equiv.Perm n) (f g : n → Bool) :
    f ∘ σ.symm = g ↔ g ∘ σ = f := by
  constructor
  · rintro rfl
    ext i
    simp
  · rintro rfl
    ext i
    simp

-- Binary rank-two expansion. Only the sums on the transported color classes matter.
private lemma rank_two (a b : n → ℂ × ℂ) (A : Equiv.Perm n → ℂ)
    (h : ∀ f g : n → Bool, ∃ r : ℝ, 0 ≤ r ∧
      (∑ σ ∈ univ.filter (fun σ : Equiv.Perm n => g ∘ σ = f), A σ) = (r : ℂ)) :
    let P (σ : Equiv.Perm n) :=
      ∏ i, ((a i).1 * (b (σ i)).1 + (a i).2 * (b (σ i)).2)
    ∑ σ, A σ * P σ = ∑ σ, ((A σ).re : ℂ) * P σ := by
  intro P
  let val (z : ℂ × ℂ) (t : Bool) := if t then z.1 else z.2
  let X (f : n → Bool) := ∏ i, val (a i) (f i)
  let Y (g : n → Bool) := ∏ j, val (b j) (g j)
  have ex (σ : Equiv.Perm n) : P σ = ∑ f, X f * Y (f ∘ σ.symm) := by
    let L (i : n) (t : Bool) := val (a i) t * val (b (σ i)) t
    calc
      P σ = ∏ i, ∑ t, L i t := by simp [P, L, val]
      _ = ∑ f, X f * Y (f ∘ σ.symm) := by
        rw [Fintype.prod_sum (κ := fun _ => Bool) L]
        refine sum_congr rfl fun f _ => ?_
        unfold L X Y
        rw [prod_mul_distrib]
        congr 1
        exact (by simpa using
          (Equiv.prod_comp σ (fun j => val (b j) ((f ∘ σ.symm) j))))
  simp only [ex, mul_sum]
  rw [sum_comm, sum_comm (f := fun σ f => ((A σ).re : ℂ) * (X f * Y (f ∘ σ.symm)))]
  refine sum_congr rfl fun f _ => ?_
  let K (σ : Equiv.Perm n) := f ∘ σ.symm
  rw [← sum_fiberwise _ K, ← sum_fiberwise (g := K)
    (f := fun σ => ((A σ).re : ℂ) * (X f * Y (f ∘ σ.symm)))]
  refine sum_congr rfl fun g _ => ?_
  obtain ⟨r, _, hr⟩ := h f g
  let B := univ.filter fun σ => K σ = g
  have eq : B = univ.filter (fun σ : Equiv.Perm n => g ∘ σ = f) := by
    ext σ
    simp only [B, K, mem_filter, left_match]
  have sums : ∑ σ ∈ B, A σ = ∑ σ ∈ B, ((A σ).re : ℂ) := by
    rw [eq, ← Complex.ofReal_sum, ← Complex.re_sum, hr, Complex.ofReal_re]
  calc
    _ = (∑ σ ∈ B, A σ) * (X f * Y g) := by
      rw [sum_mul]
      exact sum_congr rfl fun σ hσ => by rw [show f ∘ σ.symm = g from (mem_filter.mp hσ).2]
    _ = _ := by
      rw [sums, sum_mul]
      exact sum_congr rfl fun σ hσ => by rw [show f ∘ σ.symm = g from (mem_filter.mp hσ).2]

/-- Positivity of a binary mask on an arbitrary unitary matrix. -/
def H1 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (U : unitary (Matrix n n ℂ)) (f g : n → Bool),
    ∃ r : ℝ, 0 ≤ r ∧
      (Matrix.of fun i j => if f i = g j then U.val i j else 0).det * (star U.val).det = (r : ℂ)

def H2 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (U : unitary (Matrix n n ℂ))
    (c : ℂ) (x : n ⊕ n → ℂ × ℂ) (d : ℝ) (u v : n),
    let T (y : n ⊕ n → ℂ × ℂ) (i j : n) :=
      (y (.inl i)).1 * (y (.inr j)).1 + (y (.inl i)).2 * (y (.inr j)).2
    let G (σ : Equiv.Perm n) (y : n ⊕ n → ℂ × ℂ) :=
      c * ((Matrix.of fun i j => U.val i j * T y i j).det * (star U.val).det -
        ∏ i, T y i (σ i))
    let a (i : n) := x (.inl i)
    let b (i : n) := x (.inr i)
    let W (σ : Equiv.Perm n) := ((star U.val).det *
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, U.val i (σ i))).re
    let N := ∑ σ, max 0 (-W σ)
    0 < d → (∀ i, Complex.normSq (x i).1 + Complex.normSq (x i).2 = 1) →
    (∀ σ, d ≤ (G σ x).re) →
    (∀ f : n → Bool, ∃ σ τ : Equiv.Perm n, f ∘ σ.symm = f ∘ τ.symm ∧
      W σ < 0 ∧ 0 < W τ ∧ d ≤ N * ((G σ x).re - (G τ x).re)) →
    (∀ g : n → Bool, ∃ σ τ : Equiv.Perm n, g ∘ σ = g ∘ τ ∧
      W σ < 0 ∧ 0 < W τ ∧ d ≤ N * ((G σ x).re - (G τ x).re)) →
    (a u).1 * (a v).2 ≠ (a u).2 * (a v).1 →
    (∑ i, (a i).1 * star (a i).1) = ∑ i, (b i).1 * star (b i).1 →
    (∑ i, (a i).1 * star (a i).2) = ∑ i, (b i).2 * star (b i).1 →
    ∀ (J : Type) [Fintype J] (p : J → Equiv.Perm n) (w : J → ℝ),
    Fintype.card J + 2 ≤ 4 * Fintype.card n →
    (∀ j, (G (p j) x).re = d) → (∀ j, 0 < w j) → ∑ j, w j = 1 →
    (∑ j, w j * (G (p j) x).im) = 0 →
    ∃ i, i ≠ Sum.inl u ∧ i ≠ Sum.inl v ∧
      (∑ j, (w j : ℂ) * (star (x i).2 * G (p j) (Function.update x i (1,0)) -
        star (x i).1 * G (p j) (Function.update x i (0,1)))) ≠ 0

theorem main : H1 → H2 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R3_H2_R1.H2 := by
  intro mask test n _ _ U c x d u v T G a b hd hn gap
  let A (σ : Equiv.Perm n) := (star U.val).det *
    (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, U.val i (σ i))
  let W (σ : Equiv.Perm n) := (A σ).re
  let P (σ : Equiv.Perm n) := ∏ i, T x i (σ i)
  let D := (Matrix.of fun i j => U.val i j * T x i j).det * (star U.val).det
  have hf (f g : n → Bool) : ∃ r : ℝ, 0 ≤ r ∧
      (∑ σ ∈ univ.filter (fun σ : Equiv.Perm n => g ∘ σ = f), A σ) = (r : ℂ) := by
    obtain ⟨r,h,e⟩ := mask n U f g
    exact ⟨r,h,(fiber U f g).symm.trans e⟩
  have pos (f g : n → Bool) : 0 ≤ ∑ σ ∈ univ.filter (fun σ : Equiv.Perm n => g ∘ σ = f),
      W σ := by
    obtain ⟨r, hr, he⟩ := hf f g
    unfold W
    rw [← Complex.re_sum, he, Complex.ofReal_re]
    exact hr
  have total : ∑ σ, W σ = 1 := by
    have hu : U.val.det * (star U.val).det = 1 := by
      rw [← det_mul, (Unitary.mem_iff.mp U.property).2, det_one]
    have sum : ∑ σ, A σ = 1 := by
      apply Eq.trans _ hu
      unfold A
      rw [← mul_sum, mul_comm _ (star U.val).det, ← det_transpose U.val, det_apply' (U.val)ᵀ]
      simp only [transpose_apply]
    unfold W
    rw [← Complex.re_sum, sum, Complex.one_re]
  have dp : D = ∑ σ, (W σ : ℂ) * P σ :=
    (expansion U (T x)).trans (rank_two a b A hf)
  have zero : ∑ σ, W σ * (G σ x).re = 0 := by
    have h : (∑ σ, (W σ : ℂ) * G σ x) = 0 := by
      change ∑ σ, (W σ : ℂ) * (c * (D - P σ)) = 0
      simp only [mul_left_comm _ c, ← mul_sum, mul_sub, sum_sub_distrib,
        ← sum_mul, ← Complex.ofReal_sum, total, Complex.ofReal_one, one_mul, ← dp, sub_self]
    simpa only [Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re] using congrArg Complex.re h
  refine test n U c x d u v hd hn gap ?_ ?_
  · intro f
    apply obstruction (fun σ : Equiv.Perm n => f ∘ σ.symm) W (fun σ => (G σ x).re)
      total zero _ hd gap
    intro g
    simp only [left_match]
    exact pos f g
  · intro g
    exact obstruction (fun σ : Equiv.Perm n => g ∘ σ) W (fun σ => (G σ x).re)
      total zero (fun f => pos f g) hd gap

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R3_H2_R1_H2_R1
