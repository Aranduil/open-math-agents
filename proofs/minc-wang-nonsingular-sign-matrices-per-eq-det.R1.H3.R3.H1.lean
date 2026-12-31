import OMAReductions.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R3

-- Step minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H3.R3.H1: hypothesis H1 of reduction minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H3.R3
-- Adapted from the sibling R1.H3.R2.H1 proof for orders 8b+11, with an order-19 construction achieving magnitude 2^18.
-- Credit: @flash631
-- Credit: @lania980
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H3.R2.H1.lean

/-!
An even defect for a bordered sign matrix produces a family at orders
8b+11. Size 19 uses three different six-row blocks and a shift identity.

The rook and permanent machinery below was proved for the sibling
step R1.H2. That proof credits notes 3079984 and 3083418 by Harry-Jing.
The defect construction uses the panel ideas of PythonProgrammer77
(note 3214564) and the numerical center credited to lania980 in
note 3224561. All finite identities are checked below.
-/

-- Credit: @lania980
namespace WangH2

open Finset
variable {α : Type} [DecidableEq α]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L21-L21 (via LTS Wiki)
abbrev Board (α : Type) := α → α → ℤ

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L23-L23 (via LTS Wiki)
def sign (B : Board α) (i j : α) : ℤ := 1 - 2 * B i j

/-- At a nonnegative integer x, the sum over injections of the rows into the
available columns together with x extra all-ones columns. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L27-L30 (via LTS Wiki)
def rook (B : Board α) : List α → Finset α → ℤ → ℤ
  | [], _, _ => 1
  | i :: L, S, x =>
    x * rook B L S (x-1) + ∑ j ∈ S, B i j * rook B L (S.erase j) x

/-- The contribution using a distinguished extra column with entries u. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L33-L37 (via LTS Wiki)
def marked (B : Board α) (u : α → ℤ) : List α → Finset α → ℤ → ℤ
  | [], _, _ => 0
  | i :: L, S, x =>
    u i * rook B L S x + x * marked B u L S (x-1) +
      ∑ j ∈ S, B i j * marked B u L (S.erase j) x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L39-L41 (via LTS Wiki)
def ways (B : Board α) : List α → Finset α → ℤ
  | [], _ => 1
  | i :: L, S => ∑ j ∈ S, B i j * ways B L (S.erase j)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L43-L47 (via LTS Wiki)
theorem rook_zero (B : Board α) (L : List α) (S : Finset α) :
    rook B L S 0 = ways B L S := by
  induction L generalizing S with
  | nil => rfl
  | cons i L ih => simp [rook, ways, ih]


/-- Polynomial functions with integer coefficients preserve every congruence.
This weaker property alone suffices for our uniqueness argument. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L52-L53 (via LTS Wiki)
def Stable (f : ℤ → ℤ) : Prop :=
  ∀ {m x y : ℤ}, x ≡ y [ZMOD m] → f x ≡ f y [ZMOD m]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L55-L60 (via LTS Wiki)
omit [DecidableEq α] in
theorem stable_sum (S : Finset α) {f : α → ℤ → ℤ} (h : ∀ i ∈ S, Stable (f i)) :
    Stable fun x => ∑ i ∈ S, f i x := by
  intro m x y e
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum fun i hi => Int.modEq_iff_dvd.mp (h i hi e)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L62-L70 (via LTS Wiki)
theorem rook_stable (B : Board α) (L : List α) (S : Finset α) : Stable (rook B L S) := by
  induction L generalizing S with
  | nil => intro m x y _; simp [rook]
  | cons i L ih =>
    intro m x y e
    rw [rook, rook]
    refine (e.mul (ih S (e.sub (Int.ModEq.refl 1)))).add ?_
    exact stable_sum (f := fun j z => B i j * rook B L (S.erase j) z) S
      (fun j _ _ _ _ he => (Int.ModEq.refl _).mul (ih _ he)) e

/-- A congruence-preserving integer function alternating in sign is zero. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L73-L87 (via LTS Wiki)
theorem stable_alternating {f : ℤ → ℤ} (hs : Stable f)
    (ha : ∀ x, f (x+1) = -f x) : f 0 = 0 := by
  have h : ∀ m : ℕ, f (2 * (m : ℤ)) = f 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * ((m.succ : ℕ) : ℤ) = 2 * (m : ℤ) + 1 + 1 by omega, ha, ha, ih, neg_neg]
  let m := (f 0).natAbs
  have hm : (0 : ℤ) ≡ 2*(m : ℤ)+1 [ZMOD 2*(m : ℤ)+1] := by
    rw [Int.modEq_iff_dvd, sub_zero]
  have e := Int.modEq_iff_dvd.mp (hs hm)
  rw [ha, h] at e
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e (by dsimp [m]; omega)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L89-L103 (via LTS Wiki)
private theorem sum_erase_swap (S : Finset α) (f : α → Finset α → ℤ) :
    (∑ j ∈ S, ∑ k ∈ S.erase j, f k ((S.erase j).erase k)) =
      ∑ k ∈ S, ∑ j ∈ S.erase k, f k ((S.erase k).erase j) := by
  have h : ∀ (i : α) (g : α → ℤ), (∑ j ∈ S.erase i, g j) =
      ∑ j ∈ S, if j ≠ i then g j else 0 := by
    intro i g
    rw [← sum_filter, filter_ne']
  simp only [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  rw [erase_right_comm]
  simp only [ne_comm (a := k) (b := j)]

/-- Removing a free ordinary column is equivalent to weighting by the
number of free ordinary columns. The last term corrects for extra columns. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L107-L127 (via LTS Wiki)
theorem rook_erase (B : Board α) (L : List α) (S : Finset α) (x : ℤ) :
    (∑ j ∈ S, rook B L (S.erase j) x) =
      (S.card - (L.length : ℤ) + x) * rook B L S x - x * rook B L S (x-1) := by
  induction L generalizing S x with
  | nil => simp [rook]
  | cons i L ih =>
    simp only [rook, List.length_cons, Int.natCast_add, Int.natCast_one]
    rw [sum_add_distrib, ← mul_sum, ih, sum_erase_swap S (fun k T => B i k * rook B L T x)]
    have h : (∑ k ∈ S, ∑ j ∈ S.erase k, B i k * rook B L ((S.erase k).erase j) x) =
        (S.card - (L.length : ℤ) - 1 + x) * (∑ k ∈ S, B i k * rook B L (S.erase k) x) -
          x * (∑ k ∈ S, B i k * rook B L (S.erase k) (x-1)) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [← mul_sum, ih]
      have hcard : ((S.erase k).card : ℤ) = (S.card : ℤ) - 1 := by
        have := card_erase_add_one hk
        omega
      rw [hcard]
      ring
    rw [h]
    ring


/-- The auxiliary term accounts for the alternating-shift relation and
vanishes at zero, leaving just the permanent. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L132-L179 (via LTS Wiki)
theorem rook_cert (B : Board α) (L : List α) (S : Finset α) (h : S.card = L.length) :
    ∃ H : ℤ → ℤ, Stable H ∧ H 0 = 0 ∧
      ∀ x, (-2 : ℤ)^L.length * rook B L S x =
        ways (sign B) L S + H x + H (x+1) := by
  induction L generalizing S with
  | nil => exact ⟨fun _ => 0, fun _ => Int.ModEq.refl _, rfl, by simp [rook, ways]⟩
  | cons i L ih =>
    have ex : ∀ j ∈ S, ∃ H : ℤ → ℤ, Stable H ∧ H 0 = 0 ∧
        ∀ x, (-2 : ℤ)^L.length * rook B L (S.erase j) x =
          ways (sign B) L (S.erase j) + H x + H (x+1) := by
      intro j hj
      apply ih
      have := card_erase_add_one hj
      simp only [List.length_cons] at h
      omega
    choose! H hs h0 he using ex
    let g (j : α) (x : ℤ) := sign B i j * H j x
    let F (x : ℤ) := (∑ j ∈ S, g j x) - (-2 : ℤ)^L.length * x * rook B L S (x-1)
    refine ⟨F, ?_, ?_, ?_⟩
    · intro m x y hxy
      refine (stable_sum (f := g) S ?_ hxy).sub
        (((Int.ModEq.refl _).mul hxy).mul (rook_stable B L S (hxy.sub (Int.ModEq.refl _))))
      intro j hj m' x' y' he'
      exact (Int.ModEq.refl _).mul (hs j hj he')
    · have hg : ∀ j ∈ S, g j 0 = 0 := by
        intro j hj
        simp [g, h0 j hj]
      simp [F, sum_eq_zero hg]
    · intro x
      have a : (∑ j ∈ S, sign B i j * ways (sign B) L (S.erase j)) +
          (∑ j ∈ S, g j x) + (∑ j ∈ S, g j (x+1)) =
          (-2 : ℤ)^L.length * (∑ j ∈ S, sign B i j * rook B L (S.erase j) x) := by
        rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun j hj => ?_
        dsimp only [g]
        rw [mul_left_comm ((-2 : ℤ)^L.length), he j hj]
        ring
      have b : (∑ j ∈ S, sign B i j * rook B L (S.erase j) x) =
          (1+x) * rook B L S x - x * rook B L S (x-1) -
          2 * (∑ j ∈ S, B i j * rook B L (S.erase j) x) := by
        simp only [sign, sub_mul, one_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
        rw [rook_erase, h, List.length_cons]
        push_cast
        ring
      rw [b] at a
      dsimp only [F]
      rw [ways, rook, List.length_cons, pow_succ, add_sub_cancel_right]
      linarith only [a]


/-- Shift-sum evaluation, without divisions or a characteristic-zero field.
The scalar c can be used to clear denominators in the shift-sum formula. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L184-L203 (via LTS Wiki)
theorem rook_eval (B : Board α) (L : List α) (S : Finset α) (h : S.card = L.length)
    (c : ℤ) (G : ℤ → ℤ) (hs : Stable G)
    (he : ∀ x, c * rook B L S x = G x + G (x+1)) :
    c * ways (sign B) L S = 2 * (-2 : ℤ)^L.length * G 0 := by
  obtain ⟨H, hh, h0, hH⟩ := rook_cert B L S h
  let F := fun x => 2 * (-2 : ℤ)^L.length * G x - 2*c * H x - c * ways (sign B) L S
  have hf : Stable F := by
    intro m x y e
    exact (((Int.ModEq.refl _).mul (hs e)).sub
      ((Int.ModEq.refl _).mul (hh e))).sub (Int.ModEq.refl _)
  have ha : ∀ x, F (x+1) = -F x := by
    intro x
    dsimp only [F]
    have a := congrArg (fun z => c * z) (hH x)
    have b := congrArg (fun z => (-2 : ℤ)^L.length * z) (he x)
    linarith only [a,b]
  have e := stable_alternating hf ha
  dsimp only [F] at e
  rw [h0] at e
  linarith

end WangH2

/-!
# The row recursion agrees with the permanent

@lania980 with OpenAI Codex (GPT-6)
-/

namespace WangH2

open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

/-- Complete the unspecified rows of a partial permutation. The other
rows agree with a fixed permutation. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L238-L240 (via LTS Wiki)
def extensions (L : List α) (φ : Equiv.Perm α) : Finset (Equiv.Perm α) := by
  classical
  exact univ.filter fun σ => ∀ i ∉ L, σ i = φ i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L242-L245 (via LTS Wiki)
private theorem in_extensions (L : List α) (φ σ : Equiv.Perm α) :
    σ ∈ extensions L φ ↔ ∀ i ∉ L, σ i = φ i := by
  classical
  simp [extensions]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L247-L260 (via LTS Wiki)
private theorem perm_choices (L : List α) (φ σ : Equiv.Perm α)
    (h : σ ∈ extensions L φ) :
    L.toFinset.image σ = L.toFinset.image φ := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨φ.symm (σ i), ?_, φ.apply_symm_apply _⟩
    rw [List.mem_toFinset]
    by_contra e
    have hi' := (in_extensions _ _ _).mp h _ e
    rw [φ.apply_symm_apply] at hi'
    rw [σ.injective hi'] at e
    exact e (List.mem_toFinset.mp hi)
  · rw [card_image_of_injective _ φ.injective, card_image_of_injective _ σ.injective]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L262-L285 (via LTS Wiki)
private theorem extensions_filter (i : α) (L : List α) (hi : i ∉ L)
    (φ : Equiv.Perm α) (j : α) (hj : j ∈ (i :: L).toFinset.image φ) :
    (extensions (i::L) φ).filter (fun σ => σ i = j) =
      extensions L (φ.trans (Equiv.swap (φ i) j)) := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  have hswap : ∀ a ∉ i :: L, (Equiv.swap (φ i) (φ k)) (φ a) = φ a := by
    intro a ha
    apply Equiv.swap_apply_of_ne_of_ne
    · exact fun e => ha (by simp [φ.injective e])
    · exact fun e => ha (by rw [φ.injective e]; exact List.mem_toFinset.mp hk)
  ext σ
  rw [mem_filter, in_extensions, in_extensions]
  constructor
  · rintro ⟨h,e⟩ a ha
    by_cases eq : a = i
    · simpa [eq]
    · have e' : a ∉ i :: L := by simp [eq,ha]
      rw [h a e', Equiv.trans_apply, hswap _ e']
  · intro h
    constructor
    · intro a ha
      have e : a ∉ L := fun h' => ha (List.mem_cons_of_mem _ h')
      rw [h a e, Equiv.trans_apply, hswap _ ha]
    · simpa using h i hi

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L287-L318 (via LTS Wiki)
theorem ways_perm (B : Board α) (L : List α) (hn : L.Nodup)
    (φ : Equiv.Perm α) :
    ways B L (L.toFinset.image φ) =
      ∑ σ ∈ extensions L φ, ∏ i ∈ L.toFinset, B i (σ i) := by
  classical
  induction L generalizing φ with
  | nil =>
    have he : extensions [] φ = {φ} := by
      ext σ
      simp [in_extensions, Equiv.ext_iff]
    simp [ways,he]
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hn
    have ha : ∀ σ ∈ extensions (i::L) φ, σ i ∈ (i :: L).toFinset.image φ := by
      intro σ hσ
      rw [← perm_choices _ _ _ hσ]
      exact mem_image_of_mem σ (by simp)
    rw [ways, ← sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm α => σ i) ha]
    refine sum_congr rfl fun j hj => ?_
    let ψ := φ.trans (Equiv.swap (φ i) j)
    have he : ψ ∈ extensions (i::L) φ := by
      have h : ψ ∈ extensions L ψ := (in_extensions _ _ _).mpr (by simp)
      rw [← extensions_filter i L hi φ j hj] at h
      exact (mem_filter.mp h).1
    have hj' : ψ i = j := by simp [ψ]
    have hIm : ((i::L).toFinset.image φ).erase j = L.toFinset.image ψ := by
      rw [← perm_choices _ _ _ he, ← hj', ← image_erase ψ.injective]
      simp [hi]
    rw [hIm, ih hL ψ, mul_sum, extensions_filter i L hi φ j hj]
    refine sum_congr rfl fun σ hσ => ?_
    have e : σ i = j := ((in_extensions _ _ _).mp hσ i hi).trans hj'
    rw [List.toFinset_cons, prod_insert (by simpa using hi), e]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L320-L331 (via LTS Wiki)
theorem ways_permanent (B : Board α) (L : List α) (hn : L.Nodup)
    (ha : ∀ i, i ∈ L) :
    ways B L univ = (Matrix.of B).permanent := by
  classical
  have hL : L.toFinset = univ := by ext i; simp [ha]
  have he : extensions L (Equiv.refl α) = univ := by
    ext σ
    simp [in_extensions,ha]
  have h := ways_perm B L hn (Equiv.refl α)
  rw [hL,he] at h
  rw [← Matrix.permanent_transpose]
  simpa [Matrix.permanent] using h

end WangH2

/-!
# Block products and one shared column
@lania980 with OpenAI Codex (GPT-6)
-/

namespace WangH2
open Finset
variable {α β : Type} [DecidableEq α] [DecidableEq β]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L344-L348 (via LTS Wiki)
def join (A : Board α) (B : Board β) : Board (α ⊕ β)
  | .inl i, .inl j => A i j
  | .inl _, .inr _ => 0
  | .inr _, .inl _ => 1
  | .inr i, .inr j => B i j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L350-L350 (via LTS Wiki)
def cat (L : List α) (R : List β) : List (α ⊕ β) := L.map Sum.inl ++ R.map Sum.inr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L352-L360 (via LTS Wiki)
omit [DecidableEq α] [DecidableEq β] in
theorem cat_nodup {L : List α} {R : List β} (hL : L.Nodup) (hR : R.Nodup) :
    (cat L R).Nodup := by
  rw [cat, List.nodup_append]
  refine ⟨hL.map Sum.inl_injective, hR.map Sum.inr_injective, ?_⟩
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L362-L365 (via LTS Wiki)
omit [DecidableEq α] [DecidableEq β] in
theorem cat_full {L : List α} {R : List β} (hL : ∀ i, i ∈ L) (hR : ∀ i, i ∈ R) :
    ∀ i, i ∈ cat L R := by
  rintro (i | i) <;> simp [cat, hL, hR]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L367-L369 (via LTS Wiki)
theorem del_inl (S : Finset α) (T : Finset β) (i : α) :
    (S.disjSum T).erase (.inl i) = (S.erase i).disjSum T := by
  ext (j | j) <;> simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L371-L373 (via LTS Wiki)
theorem del_inr (S : Finset α) (T : Finset β) (i : β) :
    (S.disjSum T).erase (.inr i) = S.disjSum (T.erase i) := by
  ext (j | j) <;> simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L375-L378 (via LTS Wiki)
theorem shifted_card {S : Finset α} {i : α} (hi : i ∈ S) :
    ((S.erase i).card : ℤ) = (S.card : ℤ) - 1 := by
  have := card_erase_add_one hi
  omega

variable (A : Board α) (B : Board β) (u : α → ℤ) (v : β → ℤ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L382-L390 (via LTS Wiki)
private theorem merge_left (S : Finset α) (f : ℤ → ℤ) (x : ℤ) :
    x * f (x - 1 + S.card) + (∑ i ∈ S, f (x + (S.erase i).card)) =
      (x + S.card) * f (x + S.card - 1) := by
  have h : (∑ i ∈ S, f (x + (S.erase i).card)) =
      ∑ _ ∈ S, f (x + S.card - 1) := by
    refine sum_congr rfl fun i hi => ?_
    rw [shifted_card hi, ← add_sub_assoc]
  rw [h, sum_const, nsmul_eq_mul, show x - 1 + S.card = x + S.card - 1 by ring]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L392-L398 (via LTS Wiki)
theorem rook_right (R : List β) (S : Finset α) (T : Finset β) (x : ℤ) :
    rook (join A B) (R.map Sum.inr) (S.disjSum T) x = rook B R T (x + S.card) := by
  induction R generalizing S T x with
  | nil => rfl
  | cons i R ih =>
    simp only [List.map_cons, rook, sum_disjSum, join, del_inl, del_inr, one_mul, ih]
    rw [← add_assoc, merge_left]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L400-L408 (via LTS Wiki)
theorem marked_right (R : List β) (S : Finset α) (T : Finset β) (x : ℤ) :
    marked (join A B) (Sum.elim u v) (R.map Sum.inr) (S.disjSum T) x =
      marked B v R T (x + S.card) := by
  induction R generalizing S T x with
  | nil => rfl
  | cons i R ih =>
    simp only [List.map_cons, marked, sum_disjSum, join, del_inl, del_inr, one_mul, ih,
      rook_right, Sum.elim_inr]
    rw [add_assoc, ← add_assoc (x * _), merge_left, ← add_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L410-L429 (via LTS Wiki)
theorem rook_join (L : List α) (R : List β) (S : Finset α) (T : Finset β) (x : ℤ) :
    rook (join A B) (cat L R) (S.disjSum T) x =
      rook A L S x * rook B R T (x + S.card - L.length) := by
  induction L generalizing S x with
  | nil => simp [cat, rook, rook_right]
  | cons i L ih =>
    change rook (join A B) (.inl i :: cat L R) _ _ = _
    simp only [rook, sum_disjSum, join, del_inl, zero_mul, sum_const_zero, add_zero, ih]
    let y := x + S.card - ((i :: L).length : ℤ)
    have h : (∑ j ∈ S, A i j * (rook A L (S.erase j) x *
        rook B R T (x + (S.erase j).card - L.length))) =
        (∑ j ∈ S, A i j * rook A L (S.erase j) x) * rook B R T y := by
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      rw [shifted_card hj, mul_assoc]
      dsimp only [y]
      rw [show x + ((S.card : ℤ) - 1) - L.length = x + S.card - ((i::L).length : ℤ) by simp; omega]
    rw [h, show x - 1 + S.card - L.length = y by dsimp [y]; omega]
    dsimp only [y]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L431-L454 (via LTS Wiki)
theorem marked_join (L : List α) (R : List β) (S : Finset α) (T : Finset β) (x : ℤ) :
    marked (join A B) (Sum.elim u v) (cat L R) (S.disjSum T) x =
      marked A u L S x * rook B R T (x + S.card - L.length + 1) +
      rook A L S x * marked B v R T (x + S.card - L.length) := by
  induction L generalizing S x with
  | nil => simp [cat, rook, marked, marked_right]
  | cons i L ih =>
    change marked (join A B) (Sum.elim u v) (.inl i :: cat L R) _ _ = _
    simp only [marked, rook, sum_disjSum, join, del_inl, zero_mul, sum_const_zero, add_zero,
      ih, rook_join, Sum.elim_inl]
    let y := x + S.card - ((i :: L).length : ℤ)
    have h : (∑ j ∈ S, A i j * (marked A u L (S.erase j) x *
        rook B R T (x + (S.erase j).card - L.length + 1) +
        rook A L (S.erase j) x * marked B v R T (x + (S.erase j).card - L.length))) =
        (∑ j ∈ S, A i j * marked A u L (S.erase j) x) * rook B R T (y+1) +
        (∑ j ∈ S, A i j * rook A L (S.erase j) x) * marked B v R T y := by
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [shifted_card hj, show x + ((S.card : ℤ) - 1) - L.length = y by dsimp [y]; omega]
      ring
    rw [h, show x - 1 + S.card - L.length = y by dsimp [y]; omega,
      show x + S.card - L.length = y+1 by dsimp [y]; omega]
    dsimp only [y]
    ring

/-- Appending an extra sign column and an all-positive bottom row in
the sign matrix amounts to adding this border to the board. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L458-L461 (via LTS Wiki)
def border (A : Board α) (u : α → ℤ) : Board (α ⊕ Unit)
  | .inl i, .inl j => A i j
  | .inl i, .inr _ => u i
  | .inr _, _ => 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L463-L467 (via LTS Wiki)
theorem border_right (L : List α) (S : Finset α) (x : ℤ) :
    rook (border A u) (L.map Sum.inl) (S.disjSum ∅) x = rook A L S x := by
  induction L generalizing S x with
  | nil => rfl
  | cons i L ih => simp only [List.map_cons, rook, sum_disjSum, del_inl, border, ih, sum_empty, add_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L469-L477 (via LTS Wiki)
theorem border_extra (L : List α) (S : Finset α) (x : ℤ) :
    rook (border A u) (L.map Sum.inl) (S.disjSum {()}) x =
      rook A L S x + marked A u L S x := by
  induction L generalizing S x with
  | nil => simp [rook, marked]
  | cons i L ih =>
    simp only [List.map_cons, rook, marked, sum_disjSum, del_inl, del_inr, sum_singleton,
      border, erase_singleton, ih, border_right, mul_add, sum_add_distrib]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L479-L484 (via LTS Wiki)
theorem border_formula [Fintype α] (L : List α) (x : ℤ) :
    rook (border A u) (Sum.inr () :: L.map Sum.inl) univ x =
      x * (rook A L univ (x-1) + marked A u L univ (x-1)) := by
  rw [rook, ← univ_disjSum_univ, show (univ : Finset Unit) = {()} by exact univ_unique,
    border_extra]
  simp [border]

end WangH2

namespace WangH2
open Finset
variable {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L654-L657 (via LTS Wiki)
theorem full_length (L : List α) (hn : L.Nodup) (ha : ∀ i, i ∈ L) :
    (univ : Finset α).card = L.length := by
  have h : L.toFinset = univ := by ext i; simp [ha]
  rw [← h,List.toFinset_card_of_nodup hn]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L883-L890 (via LTS Wiki)
theorem permanent_reindex {α β : Type} [DecidableEq α] [Fintype α]
    [DecidableEq β] [Fintype β] (e : α ≃ β) (A : Matrix α α ℤ) :
    (Matrix.reindex e e A).permanent = A.permanent := by
  symm
  unfold Matrix.permanent
  refine Fintype.sum_equiv e.permCongr _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Equiv.permCongr_apply]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L892-L894 (via LTS Wiki)
def Attained (n : ℕ) (z : ℤ) : Prop :=
  ∃ C : Matrix (Fin n) (Fin n) ℤ,
    (∀ i j, C i j = 1 ∨ C i j = -1) ∧ C.permanent = z ∧ C.det = z

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L896-L901 (via LTS Wiki)
theorem attained_of {α : Type} [DecidableEq α] [Fintype α] {n : ℕ} {z : ℤ}
    (h : Fintype.card α = n) (A : Matrix α α ℤ) (hs : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hp : A.permanent = z) (hd : A.det = z) : Attained n z := by
  let e := Fintype.equivFinOfCardEq h
  exact ⟨Matrix.reindex e e A, fun i j => hs (e.symm i) (e.symm j),
    (permanent_reindex e A).trans hp, (Matrix.det_reindex_self e A).trans hd⟩

end WangH2

namespace WangH2
open Finset

/- Lists encode coefficients in the falling factorial basis, lowest first.
Multiplication by x after substituting x-1 just inserts a leading zero. -/
def fall : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a :: t, x => a + x * fall t (x-1)

def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: plus p q

theorem fall_plus (p q : List ℤ) (x : ℤ) :
    fall (plus p q) x = fall p x + fall q x := by
  induction p generalizing q x with
  | nil => simp [plus, fall]
  | cons a p ih =>
    cases q with
    | nil => simp [plus, fall]
    | cons b q => rw [plus, fall, ih, fall, fall]; ring

theorem fall_map (p : List ℤ) (k x : ℤ) :
    fall (p.map (k * ·)) x = k * fall p x := by
  induction p generalizing x with
  | nil => simp [fall]
  | cons a p ih => rw [List.map_cons, fall, ih, fall]; ring

def raiseBy : ℤ → List ℤ → List ℤ
  | _, [] => []
  | j, a :: t => (a + (j+1) * t.headD 0) :: raiseBy (j+1) t

theorem fall_raise (p : List ℤ) (j x : ℤ) :
    fall (raiseBy j p) x = fall p (x+1) + j * fall p.tail x := by
  induction p generalizing j x with
  | nil => simp [raiseBy, fall]
  | cons a t ih =>
    rw [raiseBy, fall, ih, sub_add_cancel, fall, add_sub_cancel_right, List.tail_cons]
    have h : t.headD 0 + x * fall t.tail (x-1) = fall t x := by
      cases t <;> simp [fall]
    linear_combination (j+1) * h

def liftBy : ℕ → List ℤ → List ℤ
  | 0, p => p
  | k+1, p => raiseBy 0 (liftBy k p)

theorem fall_lift (p : List ℤ) (k : ℕ) (x : ℤ) :
    fall (liftBy k p) x = fall p (x+k) := by
  induction k generalizing x with
  | zero => simp [liftBy]
  | succ k ih =>
    rw [liftBy, fall_raise, zero_mul, add_zero, ih, Nat.cast_succ]
    congr 1
    ring

variable {α : Type} [DecidableEq α]

theorem fall_sum (S : List α) (h : S.Nodup) (f : α → List ℤ) (x : ℤ) :
    fall ((S.map f).foldr plus []) x = ∑ j ∈ S.toFinset, fall (f j) x := by
  induction S with
  | nil => simp [fall]
  | cons i S ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.foldr_cons, fall_plus, ih hs, List.toFinset_cons,
      sum_insert (by simpa using hi)]

end WangH2


namespace WangH2
open Finset
variable {α : Type} [DecidableEq α]

/-- On every remaining row a deleted column is either forbidden,
or freely available and therefore counted by the parameter. -/
theorem insert_const (B : Board α) (u : α → ℤ) (L : List α) (S : Finset α)
    (j : α) (hj : j ∉ S) (c : ℤ) (hc : c = 0 ∨ c = 1)
    (h : ∀ i ∈ L, B i j = c) (x : ℤ) :
    rook B L (insert j S) x = rook B L S (x+c) ∧
    marked B u L (insert j S) x = marked B u L S (x+c) := by
  induction L generalizing S x with
  | nil => exact ⟨rfl,rfl⟩
  | cons i L ih =>
    have hi := h i (by simp)
    have ht : ∀ a ∈ L, B a j = c := fun a ha => h a (by simp [ha])
    have hr : (∑ k ∈ S, B i k * rook B L ((insert j S).erase k) x) =
        ∑ k ∈ S, B i k * rook B L (S.erase k) (x+c) := by
      refine sum_congr rfl fun k hk => ?_
      rw [erase_insert_of_ne (show j ≠ k from fun e => hj (e ▸ hk)),
          (ih _ (notMem_mono (erase_subset _ _) hj) ht x).1]
    have hm : (∑ k ∈ S, B i k * marked B u L ((insert j S).erase k) x) =
        ∑ k ∈ S, B i k * marked B u L (S.erase k) (x+c) := by
      refine sum_congr rfl fun k hk => ?_
      rw [erase_insert_of_ne (show j ≠ k from fun e => hj (e ▸ hk)),
          (ih _ (notMem_mono (erase_subset _ _) hj) ht x).2]
    have h1 := ih S hj ht (x-1)
    have h2 := ih S hj ht x
    simp only [rook, marked, sum_insert hj, erase_insert hj, hi, hr, hm, h1.1, h1.2, h2.1]
    rcases hc with rfl | rfl <;> simp [add_mul]
    constructor <;> ring

end WangH2

namespace WangH2
open Finset
variable {α : Type} [DecidableEq α]

/-- Retain just the mixed columns and the number of full columns. -/
def trim (B : Board α) (L : List α) : List α → List α → List α × ℕ
  | [], T => (T,0)
  | j :: S, T =>
    if L.all (fun i => B i j == 0) then trim B L S T
    else if L.all (fun i => B i j == 1) then
      let r := trim B L S T
      (r.1,r.2+1)
    else trim B L S (j::T)

theorem trim_correct (B : Board α) (u : α → ℤ) (L S T : List α)
    (h : (S ++ T).Nodup) (x : ℤ) :
    (trim B L S T).1.Nodup ∧
    rook B L (S ++ T).toFinset x =
      rook B L (trim B L S T).1.toFinset (x+(trim B L S T).2) ∧
    marked B u L (S ++ T).toFinset x =
      marked B u L (trim B L S T).1.toFinset (x+(trim B L S T).2) := by
  induction S generalizing T x with
  | nil => simpa [trim] using h
  | cons j S ih =>
    rw [List.cons_append] at h
    obtain ⟨hj, hs⟩ := List.nodup_cons.mp h
    have hj' : j ∉ (S ++ T).toFinset := by simpa using hj
    rw [List.cons_append, List.toFinset_cons, trim]
    split
    · next hc =>
        have hz := insert_const B u L _ j hj' 0 (Or.inl rfl)
          (by simpa only [List.all_eq_true, beq_iff_eq] using hc) x
        rw [hz.1, hz.2, add_zero]
        exact ih T hs x
    · split
      · next hc =>
          have ho := insert_const B u L _ j hj' 1 (Or.inr rfl)
            (by simpa only [List.all_eq_true, beq_iff_eq] using hc) x
          rw [ho.1, ho.2]
          have he : x + ((trim B L S T).2 + 1 : ℕ) = x + 1 + (trim B L S T).2 := by
            push_cast
            ring
          simp only [he]
          exact ih T hs (x+1)
      · have hp : (S ++ j::T).Perm (j::(S ++ T)) := List.perm_middle
        have eq : insert j (S ++ T).toFinset = (S ++ j::T).toFinset := by
          ext i
          simp
        rw [eq]
        exact ih (j::T) (hp.nodup_iff.mpr h) x

theorem filter_except (T : List α) (j : α) :
    (T.filter (fun i => i != j)).toFinset = T.toFinset.erase j := by
  ext i
  simp [and_comm]

end WangH2

namespace WangH2
open Finset
variable {α : Type} [DecidableEq α]

def terms (S : List α) (w : α → ℤ) (f : α → List ℤ) : List ℤ :=
  (S.map fun j => if w j = 0 then [] else (f j).map (w j * ·)).foldr plus []

theorem fall_terms (S : List α) (w : α → ℤ) (f : α → List ℤ)
    (hs : S.Nodup) (x : ℤ) :
    fall (terms S w f) x = ∑ j ∈ S.toFinset, w j * fall (f j) x := by
  rw [terms, fall_sum S hs]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : w j = 0
  · simp [hj, fall]
  · rw [if_neg hj, fall_map]

/-- Compute both polynomials in a single recursion on the remaining rows. -/
def fast (B : Board α) (u : α → ℤ) :
    List α → List α → List ℤ × List ℤ
  | [], _ => ([1], [])
  | i :: L, S =>
    let r := trim B (i::L) S []
    let base := fast B u L r.1
    let skip := fun j => fast B u L (r.1.filter fun a => a != j)
    (liftBy r.2 (plus (0 :: base.1) (terms r.1 (B i) fun j => (skip j).1)),
     liftBy r.2 (plus (plus (base.1.map (u i * ·)) (0 :: base.2))
       (terms r.1 (B i) fun j => (skip j).2)))

theorem fast_correct (B : Board α) (u : α → ℤ) (L S : List α)
    (hs : S.Nodup) (x : ℤ) :
    fall (fast B u L S).1 x = rook B L S.toFinset x ∧
    fall (fast B u L S).2 x = marked B u L S.toFinset x := by
  induction L generalizing S x with
  | nil => simp [fast, fall, rook, marked]
  | cons i L ih =>
    obtain ⟨ht,hr,hm⟩ := trim_correct B u (i::L) S [] (by simpa using hs) x
    rw [List.append_nil] at hr hm
    let T := (trim B (i::L) S []).1
    let y := x + (trim B (i::L) S []).2
    have hi (j : α) := ih (T.filter fun a => a != j) (List.Nodup.filter _ ht) y
    rw [hr, hm, fast]
    simp only [fall_lift, fall_plus, fall, zero_add, fall_map, fall_terms _ _ _ ht, rook, marked]
    rw [(ih T ht (y-1)).1, (ih T ht (y-1)).2, (ih T ht y).1]
    constructor
    · congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [(hi j).1, filter_except]
    · congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [(hi j).2, filter_except]

theorem fast_univ [Fintype α] (B : Board α) (u : α → ℤ) (L S : List α)
    (f g : List ℤ) (hs : S.Nodup) (hf : ∀ j, j ∈ S)
    (hc : fast B u L S = (f,g)) (x : ℤ) :
    rook B L univ x = fall f x ∧ marked B u L univ x = fall g x := by
  have e : S.toFinset = univ := by ext j; simp [hf]
  have h := fast_correct B u L S hs x
  rw [e,hc] at h
  exact ⟨h.1.symm,h.2.symm⟩

end WangH2

namespace WangH2
open Finset

/- Masks are read from the least significant bit. In the names below,
A4 and A8 are the elementary frames and C is the central board.
The three T blocks are specific to the order 19 example. -/
def bitAt (a j : ℕ) : ℤ := if a / 2^j % 2 = 0 then 0 else 1
def bits {n : ℕ} (r : List ℕ) : Board (Fin n) :=
  fun i j => bitAt (r.getD i.val 0) j.val

def BA4 : Board (Fin 4) := bits [1,3,6,14]
def uA4 : Fin 4 → ℤ := fun i => bitAt 3 i.val
def LA4 : List (Fin 4) := [0,1,2,3]
def pA4 : Fin 4 → ℤ := ![1,0,0,1]

def BA8 : Board (Fin 8) := bits [1,3,6,14,31,63,126,254]
def uA8 : Fin 8 → ℤ := fun i => bitAt 51 i.val
def LA8 : List (Fin 8) := [0,1,2,3,4,5,6,7]
def pA8 : Fin 8 → ℤ := ![1,0,0,0,0,0,0,1]

def BC : Board (Fin 10) := bits [1023,926,996,972,1012,1016,192,896,768,512]
def uC : Fin 10 → ℤ := fun i => bitAt 632 i.val
def LC : List (Fin 10) := [9,6,8,7,1,3,0,5,2,4]
def pC : Fin 10 → ℤ := ![1,0,0,0,0,0,0,0,0,0]

def BT1 : Board (Fin 6) := bits [7,33,12,30,3,49]
def uT1 : Fin 6 → ℤ := fun i => bitAt 60 i.val
def LT1 : List (Fin 6) := [2,3,0,4,1,5]
def pT1 : Fin 6 → ℤ := ![0,1,0,1,0,0]

def BT2 : Board (Fin 6) := bits [15,61,49,56,2,17]
def uT2 : Fin 6 → ℤ := fun i => bitAt 7 i.val
def LT2 : List (Fin 6) := [4,0,1,3,2,5]
def pT2 : Fin 6 → ℤ := ![0,1,0,0,1,0]

def BT3 : Board (Fin 6) := bits [39,57,34,3,13,59]
def uT3 : Fin 6 → ℤ := fun i => bitAt 13 i.val
def LT3 : List (Fin 6) := [3,2,4,0,5,1]
def pT3 : Fin 6 → ℤ := ![1,-1,-1,-1,0,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem dataA4 : fast BA4 uA4 LA4 [0,1,2,3] =
    ([1,12,18,8,1],
     [9,21,13,2]) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem dataA8 : fast BA8 uA8 LA8 [0,1,2,3,4,5,6,7] =
    ([1,204,2106,5176,4727,1920,368,32,1],
     [153,2607,8891,10354,5100,1146,114,4]) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem dataT1 : fast BT1 uT1 LT1 [0,1,2,3,4,5] =
    ([7,88,228,218,90,16,1],
     [55,290,423,236,53,4]) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem dataT2 : fast BT2 uT2 LT2 [0,1,2,3,4,5] =
    ([11,118,300,281,110,18,1],
     [45,227,336,190,42,3]) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem dataT3 : fast BT3 uT3 LT3 [0,1,2,3,4,5] =
    ([13,178,450,386,136,20,1],
     [123,561,668,296,52,3]) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem dataC : fast BC uC LC [0,1,2,3,4,5,6,7,8,9] =
    ([4,1334,24635,108786,177329,130884,48677,9578,996,51,1],
     [780,27705,179885,383720,348147,153099,34686,4073,232,5]) := by decide +kernel

end WangH2

namespace WangH2
open Finset
variable {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

/- Generalize the Seed structure of the earlier proof. Both the
determinant of the board and the marked defect may now vary. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L637-L652 (via LTS Wiki)
structure Tile (α : Type) [DecidableEq α] [Fintype α] where
  B : Board α
  u : α → ℤ
  L : List α
  p : α → ℤ
  nodup : L.Nodup
  full : ∀ i, i ∈ L
  board : ∀ i j, B i j = 0 ∨ B i j = 1
  col : ∀ i, u i = 0 ∨ u i = 1
  row : ∀ j, ∑ i, p i * B i j = 1

namespace Tile
def P (a : Tile α) (x : ℤ) := rook a.B a.L univ x
def M (a : Tile α) (x : ℤ) := marked a.B a.u a.L univ x
def D (a : Tile α) (x : ℤ) := (2*x+1) * (a.P x - a.P (x-1)) - 4*x * a.M (x-1)
def weight (a : Tile α) := 1 - ∑ i, a.p i
def charge (a : Tile α) := ∑ i, a.p i * a.u i
def det (a : Tile α) := (Matrix.of a.B).det

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L661-L662 (via LTS Wiki)
theorem len (a : Tile α) : (univ : Finset α).card = a.L.length :=
  full_length _ a.nodup a.full

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L675-L712 (via LTS Wiki)
def product (a : Tile α) (b : Tile β) : Tile (α ⊕ β) where
  B := join a.B b.B
  u := Sum.elim a.u b.u
  L := cat a.L b.L
  p := Sum.elim (fun i => b.weight * a.p i) b.p
  nodup := cat_nodup a.nodup b.nodup
  full := cat_full a.full b.full
  board := by
    rintro (i|i) (j|j)
    · exact a.board i j
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact b.board i j
  col := by rintro (i|i); exact a.col i; exact b.col i
  row := by
    rintro (j|j)
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, join, mul_one,
        mul_assoc, ← mul_sum, a.row, weight]
      ring
    · simp [Fintype.sum_sum_type, join, b.row]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L664-L667 (via LTS Wiki)
theorem prod_P (a : Tile α) (b : Tile β) (x : ℤ) :
    (a.product b).P x = a.P x * b.P x := by
  change rook (join a.B b.B) (cat a.L b.L) univ x = _
  rw [← univ_disjSum_univ, rook_join, a.len, add_sub_cancel_right]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L669-L673 (via LTS Wiki)
theorem prod_M (a : Tile α) (b : Tile β) (x : ℤ) :
    (a.product b).M x = a.M x * b.P (x+1) + a.P x * b.M x := by
  change marked (join a.B b.B) (Sum.elim a.u b.u) (cat a.L b.L) univ x = _
  rw [← univ_disjSum_univ, marked_join, a.len, add_sub_cancel_right]
  rfl

theorem prod_D (a : Tile α) (b : Tile β) (x : ℤ) :
    (a.product b).D x = a.D x * b.P x + a.P (x-1) * b.D x := by
  unfold D
  rw [prod_P, prod_P, prod_M, sub_add_cancel]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L675-L712 (via LTS Wiki)
theorem prod_weight (a : Tile α) (b : Tile β) :
    (a.product b).weight = a.weight * b.weight := by
  simp only [weight, product, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_sum]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L675-L712 (via LTS Wiki)
theorem prod_charge (a : Tile α) (b : Tile β) :
    (a.product b).charge = b.weight * a.charge + b.charge := by
  simp only [charge, product, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    mul_assoc, ← mul_sum]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L675-L712 (via LTS Wiki)
theorem prod_det (a : Tile α) (b : Tile β) :
    (a.product b).det = a.det * b.det := by
  have e : Matrix.of (join a.B b.B) =
      Matrix.fromBlocks (Matrix.of a.B) 0 (Matrix.of fun _ _ => (1 : ℤ)) (Matrix.of b.B) := by
    ext (i|i) (j|j) <;> rfl
  change (Matrix.of (join a.B b.B)).det = _
  rw [e, Matrix.det_fromBlocks_zero₁₂]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L714-L714 (via LTS Wiki)
def signs (a : Tile α) := Matrix.of (sign (border a.B a.u))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L716-L722 (via LTS Wiki)
theorem is_sign (a : Tile α) : ∀ i j, a.signs i j = 1 ∨ a.signs i j = -1 := by
  rintro (i|i) (j|j)
  · rcases a.board i j with e | e <;> simp [signs, sign, border, e]
  · rcases a.col i with e | e <;> simp [signs, sign, border, e]
  · simp [signs, sign, border]
  · simp [signs, sign, border]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L747-L771 (via LTS Wiki)
theorem det_signs (a : Tile α) :
    a.signs.det = (-2 : ℤ)^Fintype.card α * (1-a.charge) * a.det := by
  let J : Matrix Unit α ℤ := Matrix.of fun _ _ => 1
  let V : Matrix α Unit ℤ := Matrix.of fun i _ => 1 - 2*a.u i
  let U := Matrix.replicateCol Unit a.u
  let Q := Matrix.replicateRow Unit a.p
  have hc : a.signs = Matrix.fromBlocks (Matrix.of (sign a.B)) V J 1 := by
    ext (i|i) (j|j)
    · rfl
    · rfl
    · rfl
    · simp [signs, sign, border]
  have hp : Q * Matrix.of a.B = J := by
    ext i j
    simpa [Q,J,Matrix.mul_apply] using a.row j
  have hr : (1 - U * Q).det = 1 - a.charge := by
    rw [Matrix.det_one_sub_mul_comm, Matrix.det_unique]
    simp [U,Q,Matrix.mul_apply,charge]
  have h : Matrix.of (sign a.B) - V * J = (-2 : ℤ) • ((1 - U * Q) * Matrix.of a.B) := by
    rw [sub_mul, one_mul, Matrix.mul_assoc, hp]
    ext i j
    simp [sign, V, J, U, Matrix.mul_apply]
    ring
  rw [hc, Matrix.det_fromBlocks_one₂₂, h, Matrix.det_smul, Matrix.det_mul, hr, mul_assoc]
  rfl

end Tile
end WangH2

namespace WangH2
open Finset

/-- For an integer polynomial, symmetry of the shift sum about zero
forces equality of the first two values. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L206-L221 (via LTS Wiki)
theorem reflect_zero (f : ℤ → ℤ) (hs : Stable f)
    (he : ∀ x, f x + f (x+1) = f (-x) + f (-x+1)) : f 0 = f 1 := by
  have hf : Stable (fun x => f x - f (1-x)) := by
    intro m x y e
    exact (hs e).sub (hs ((Int.ModEq.refl _).sub e))
  have ha : ∀ x, f (x+1) - f (1-(x+1)) = -(f x - f (1-x)) := by
    intro x
    rw [show (1:ℤ)-(x+1) = -x by ring, show (1:ℤ)-x = -x+1 by ring]
    linarith only [he x]
  simpa [sub_eq_zero] using stable_alternating hf ha

namespace Tile
variable {α : Type} [DecidableEq α] [Fintype α]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L724-L745 (via LTS Wiki)
theorem cert (a : Tile α) :
    ∃ H : ℤ → ℤ, Stable H ∧ H 0 = 0 ∧
      ∀ x, (-2 : ℤ)^(Fintype.card α+1) * (x * (a.P (x-1) + a.M (x-1))) =
        a.signs.permanent + H x + H (x+1) := by
  let L : List (α ⊕ Unit) := Sum.inr () :: a.L.map Sum.inl
  have hn : L.Nodup := List.nodup_cons.mpr ⟨by simp, a.nodup.map Sum.inl_injective⟩
  have hf : ∀ i, i ∈ L := by rintro (i|⟨⟩) <;> simp [L,a.full]
  have hl : L.length = Fintype.card α + 1 := by
    simpa [L] using congrArg Nat.succ a.len.symm
  obtain ⟨H,hs,h0,he⟩ := rook_cert (border a.B a.u) L univ (full_length _ hn hf)
  refine ⟨H,hs,h0,fun x => ?_⟩
  specialize he x
  rw [ways_permanent _ _ hn hf, hl] at he
  dsimp only [L] at he
  rw [border_formula] at he
  exact he

/-- Only the defect must be even. The bordered board itself need not
have an even factorial rook polynomial. -/
theorem per_even (a : Tile α) (he : ∀ x, a.D (-x) = a.D x) :
    2 * a.signs.permanent = (-2 : ℤ)^Fintype.card α * (2 * a.P (-1) + a.D 0) := by
  obtain ⟨H,hs,h0,hh⟩ := a.cert
  let k := (-2 : ℤ)^(Fintype.card α+1)
  let f := fun x => k * ((2*x-1) * a.P (x-1)) - 4 * H x
  have hf : Stable f := by
    intro m x y e
    have hp := rook_stable a.B a.L univ (e.sub (Int.ModEq.refl 1))
    exact ((Int.ModEq.refl k).mul ((((Int.ModEq.refl 2).mul e).sub
      (Int.ModEq.refl 1)).mul hp)).sub ((Int.ModEq.refl 4).mul (hs e))
  have eq (x : ℤ) : f x + f (x+1) = k * a.D x + 4 * a.signs.permanent := by
    dsimp only [f, k, D]
    rw [add_sub_cancel_right]
    linarith only [hh x]
  have h : f 0 = f 1 := reflect_zero f hf (fun x => by rw [eq, eq, he])
  have hz := eq 0
  rw [zero_add, ← h] at hz
  dsimp only [f,k] at hz
  rw [h0, pow_succ, zero_sub] at hz
  linarith only [hz]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L724-L745 (via LTS Wiki)
theorem per_shift (a : Tile α) (G : ℤ → ℤ) (hs : Stable G) (h0 : G 0 = 4)
    (he : ∀ x, 8 * (x * (a.P (x-1) + a.M (x-1))) = G x + G (x+1)) :
    a.signs.permanent = (-2 : ℤ)^(Fintype.card α+1) := by
  let L : List (α ⊕ Unit) := Sum.inr () :: a.L.map Sum.inl
  have hn : L.Nodup := List.nodup_cons.mpr ⟨by simp, a.nodup.map Sum.inl_injective⟩
  have hf : ∀ i, i ∈ L := by rintro (i|⟨⟩) <;> simp [L,a.full]
  have hl : L.length = Fintype.card α + 1 := by
    simpa [L] using congrArg Nat.succ a.len.symm
  have e : ∀ x, 8 * rook (border a.B a.u) L univ x = G x + G (x+1) := by
    intro x
    dsimp only [L]
    rw [border_formula]
    exact he x
  have h := rook_eval _ _ _ (full_length _ hn hf) 8 G hs e
  rw [ways_permanent _ _ hn hf, hl, h0] at h
  unfold signs
  linarith only [h]

end Tile
end WangH2

namespace WangH2
open Finset

/-- One elementary elimination certificate. Both diagonal products
are over the integers, so no division or pivot estimates are used. -/
theorem elim_det {n : ℕ} (B : Board (Fin n)) (U : Matrix (Fin n) (Fin n) ℤ)
    (d : ℤ) (hl : ∀ i j, i < j → U i j = 0) (ho : ∀ i, U i i = 1)
    (hu : ∀ i j, j < i → (∑ k, U i k * B k j) = 0)
    (hd : (∏ i, ∑ k, U i k * B k i) = d) :
    (Matrix.of B).det = d := by
  have hlo : U.IsLowerTriangular := fun i j hij => hl i j hij
  have hup : (U * Matrix.of B).IsUpperTriangular := by
    intro i j hij
    exact hu i j hij
  have hone : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hlo]
    exact prod_eq_one fun i _ => ho i
  have h := Matrix.det_of_isUpperTriangular hup
  rw [Matrix.det_mul, hone, one_mul] at h
  exact h.trans hd

theorem lower_det {n : ℕ} (B : Board (Fin n))
    (hl : ∀ i j, i < j → B i j = 0) (ho : ∀ i, B i i = 1) :
    (Matrix.of B).det = 1 := by
  have h : (Matrix.of B).IsLowerTriangular := fun i j hij => hl i j hij
  rw [Matrix.det_of_isLowerTriangular _ h]
  exact prod_eq_one fun i _ => ho i

def tA4 : Tile (Fin 4) where
  B := BA4
  u := uA4
  L := LA4
  p := pA4
  nodup := by decide
  full := by decide
  board := by decide +kernel
  col := by decide
  row := by decide +kernel

theorem detA4 : tA4.det = 1 := by
  exact lower_det BA4 (by decide +kernel) (by decide +kernel)

theorem statA4 : tA4.weight = -1 ∧ tA4.charge = 1 := by decide +kernel

theorem pmA4 (x : ℤ) : tA4.P x = fall [1,12,18,8,1] x ∧
    tA4.M x = fall [9,21,13,2] x := by
  exact fast_univ BA4 uA4 LA4 [0,1,2,3] _ _ (by decide) (by decide) dataA4 x

def tA8 : Tile (Fin 8) where
  B := BA8
  u := uA8
  L := LA8
  p := pA8
  nodup := by decide
  full := by decide
  board := by decide +kernel
  col := by decide
  row := by decide +kernel

theorem detA8 : tA8.det = 1 := by
  exact lower_det BA8 (by decide +kernel) (by decide +kernel)

theorem statA8 : tA8.weight = -1 ∧ tA8.charge = 1 := by decide +kernel

theorem pmA8 (x : ℤ) : tA8.P x = fall [1,204,2106,5176,4727,1920,368,32,1] x ∧
    tA8.M x = fall [153,2607,8891,10354,5100,1146,114,4] x := by
  exact fast_univ BA8 uA8 LA8 [0,1,2,3,4,5,6,7] _ _ (by decide) (by decide) dataA8 x

def tC : Tile (Fin 10) where
  B := BC
  u := uC
  L := LC
  p := pC
  nodup := by decide
  full := by decide
  board := by decide +kernel
  col := by decide
  row := by decide +kernel

def UC : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, -1, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 2, -1, -1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

theorem detC : tC.det = 2 := by
  exact elim_det BC UC (2) (by intro i; fin_cases i <;> decide +kernel)
    (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

theorem statC : tC.weight = 0 ∧ tC.charge = 0 := by decide +kernel

theorem pmC (x : ℤ) : tC.P x = fall [4,1334,24635,108786,177329,130884,48677,9578,996,51,1] x ∧
    tC.M x = fall [780,27705,179885,383720,348147,153099,34686,4073,232,5] x := by
  exact fast_univ BC uC LC [0,1,2,3,4,5,6,7,8,9] _ _ (by decide) (by decide) dataC x

def tT1 : Tile (Fin 6) where
  B := BT1
  u := uT1
  L := LT1
  p := pT1
  nodup := by decide
  full := by decide
  board := by decide +kernel
  col := by decide
  row := by decide +kernel

def UT1 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 0, 0, 0, 0, 0;
     -1, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     -1, 1, 0, 1, 0, 0;
     0, -1, 1, -1, 1, 0;
     0, -2, 1, -1, 1, 1]

theorem detT1 : tT1.det = -1 := by
  exact elim_det BT1 UT1 (-1) (by intro i; fin_cases i <;> decide +kernel)
    (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

theorem statT1 : tT1.weight = -1 ∧ tT1.charge = 1 := by decide +kernel

theorem pmT1 (x : ℤ) : tT1.P x = fall [7,88,228,218,90,16,1] x ∧
    tT1.M x = fall [55,290,423,236,53,4] x := by
  exact fast_univ BT1 uT1 LT1 [0,1,2,3,4,5] _ _ (by decide) (by decide) dataT1 x

def tT2 : Tile (Fin 6) where
  B := BT2
  u := uT2
  L := LT2
  p := pT2
  nodup := by decide
  full := by decide
  board := by decide +kernel
  col := by decide
  row := by decide +kernel

def UT2 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 0, 0, 0, 0, 0;
     -1, 1, 0, 0, 0, 0;
     0, -1, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     -1, 1, 0, 0, 1, 0;
     0, 0, -1, 0, 0, 1]

theorem detT2 : tT2.det = -1 := by
  exact elim_det BT2 UT2 (-1) (by intro i; fin_cases i <;> decide +kernel)
    (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

theorem statT2 : tT2.weight = -1 ∧ tT2.charge = 1 := by decide +kernel

theorem pmT2 (x : ℤ) : tT2.P x = fall [11,118,300,281,110,18,1] x ∧
    tT2.M x = fall [45,227,336,190,42,3] x := by
  exact fast_univ BT2 uT2 LT2 [0,1,2,3,4,5] _ _ (by decide) (by decide) dataT2 x

def tT3 : Tile (Fin 6) where
  B := BT3
  u := uT3
  L := LT3
  p := pT3
  nodup := by decide
  full := by decide
  board := by decide +kernel
  col := by decide
  row := by decide +kernel

def UT3 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 0, 0, 0, 0, 0;
     -1, 1, 0, 0, 0, 0;
     -1, 1, 1, 0, 0, 0;
     0, -1, -1, 1, 0, 0;
     -1, -1, 0, 1, 1, 0;
     0, -1, -1, 0, 0, 1]

theorem detT3 : tT3.det = -1 := by
  exact elim_det BT3 UT3 (-1) (by intro i; fin_cases i <;> decide +kernel)
    (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

theorem statT3 : tT3.weight = 1 ∧ tT3.charge = -1 := by decide +kernel

theorem pmT3 (x : ℤ) : tT3.P x = fall [13,178,450,386,136,20,1] x ∧
    tT3.M x = fall [123,561,668,296,52,3] x := by
  exact fast_univ BT3 uT3 LT3 [0,1,2,3,4,5] _ _ (by decide) (by decide) dataT3 x

end WangH2

namespace WangH2
open Finset
variable {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

/-- Joining two of the elementary frames gives weight one and no charge. -/
structure Frame (a : Tile α) (s : ℤ) : Prop where
  det : a.det = 1
  weight : a.weight = s
  charge : 2 * a.charge = 1 - s
  val : a.P (-1) = 1
  reflect : ∀ x, a.P (-x-1) = a.P x
  defect : ∀ x, a.D x = 0

structure Core (a : Tile α) : Prop where
  det : a.det = 2
  charge : a.charge = 0
  val : a.P (-1) = 0
  base : a.D 0 = 4
  even : ∀ x, a.D (-x) = a.D x

set_option maxHeartbeats 1800000 in
theorem frameA4 : Frame tA4 (-1) := by
  refine ⟨detA4,statA4.1,by rw [statA4.2]; norm_num,?_,?_,?_⟩
  · rw [(pmA4 _).1]; decide
  · intro x
    rw [(pmA4 _).1, (pmA4 x).1]
    simp only [fall]
    ring
  · intro x
    rw [Tile.D, (pmA4 x).1, (pmA4 (x-1)).1, (pmA4 (x-1)).2]
    simp only [fall]
    ring

set_option maxHeartbeats 1800000 in
theorem frameA8 : Frame tA8 (-1) := by
  refine ⟨detA8,statA8.1,by rw [statA8.2]; norm_num,?_,?_,?_⟩
  · rw [(pmA8 _).1]; decide
  · intro x
    rw [(pmA8 _).1, (pmA8 x).1]
    simp only [fall]
    ring
  · intro x
    rw [Tile.D, (pmA8 x).1, (pmA8 (x-1)).1, (pmA8 (x-1)).2]
    simp only [fall]
    ring

set_option maxHeartbeats 3200000 in
theorem coreC : Core tC := by
  refine ⟨detC,statC.2,?_,?_,?_⟩
  · rw [(pmC _).1]; decide
  · rw [Tile.D, (pmC 0).1, (pmC (0-1)).1, (pmC (0-1)).2]
    decide
  · intro x
    rw [Tile.D, Tile.D, (pmC (-x)).1, (pmC (-x-1)).1, (pmC (-x-1)).2,
      (pmC x).1, (pmC (x-1)).1, (pmC (x-1)).2]
    simp only [fall]
    ring

end WangH2

namespace WangH2
variable {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]
variable {a : Tile α} {b : Tile β} {s t : ℤ}

theorem Frame.product (h : Frame a s) (k : Frame b t) :
    Frame (a.product b) (s*t) := by
  constructor
  · rw [Tile.prod_det, h.det, k.det, one_mul]
  · rw [Tile.prod_weight, h.weight, k.weight]
  · rw [Tile.prod_charge, k.weight, mul_add, mul_left_comm 2, h.charge, k.charge]
    ring
  · rw [Tile.prod_P, h.val, k.val, one_mul]
  · intro x
    rw [Tile.prod_P, Tile.prod_P, h.reflect, k.reflect]
  · intro x
    rw [Tile.prod_D, h.defect, k.defect, zero_mul, mul_zero, zero_add]

/-- Equal frames on both sides leave an even defect. -/
theorem Frame.around (h : Frame a 1) (k : Core b) :
    Core (a.product (b.product a)) := by
  have hz : a.charge = 0 := by linarith only [h.charge]
  have e (x : ℤ) : (a.product (b.product a)).D x =
      a.P (x-1) * (b.D x * a.P x) := by
    rw [Tile.prod_D, Tile.prod_D, h.defect, zero_mul, zero_add, mul_zero, add_zero]
  constructor
  · rw [Tile.prod_det, Tile.prod_det, h.det, k.det, one_mul, mul_one]
  · rw [Tile.prod_charge, Tile.prod_charge, hz, k.charge, mul_zero, mul_zero, add_zero, add_zero]
  · rw [Tile.prod_P, Tile.prod_P, k.val, zero_mul, mul_zero]
  · have h0 : a.P 0 = 1 := by simpa [h.val] using (h.reflect 0).symm
    rw [e, zero_sub, h.val, k.base, h0, mul_one, one_mul]
  · intro x
    have he : a.P (-x) = a.P (x-1) := by
      rw [← h.reflect (x-1), show -(x-1)-1 = -x by ring]
    rw [e, e, h.reflect, k.even, he]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L938-L940 (via LTS Wiki)
def HaveFrame (k : ℕ) : Prop :=
  ∃ (α : Type) (_ : DecidableEq α) (_ : Fintype α),
    Fintype.card α = 4*k ∧ ∃ a : Tile α, Frame a 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2.lean#L942-L954 (via LTS Wiki)
theorem frames (k : ℕ) : HaveFrame (k+2) := by
  have h : Frame (tA4.product tA4) 1 := by
    simpa using frameA4.product frameA4
  induction k using Nat.twoStepInduction with
  | zero =>
    exact ⟨Fin 4 ⊕ Fin 4, inferInstance, inferInstance, by simp, _, h⟩
  | one =>
    exact ⟨Fin 4 ⊕ Fin 8, inferInstance, inferInstance, by simp, _,
      by simpa using frameA4.product frameA8⟩
  | more n ih _ =>
    obtain ⟨γ,_,_,hc,A,hA⟩ := ih
    exact ⟨γ ⊕ (Fin 4 ⊕ Fin 4), inferInstance, inferInstance, by simp [hc]; omega,
      A.product (tA4.product tA4), by simpa using hA.product h⟩

theorem Core.attain (h : Core a) (k : ℕ) (hc : Fintype.card α = 8*k+10) :
    Attained (8*k+11) (2^(8*k+11)) := by
  have hs : (-2 : ℤ)^Fintype.card α = 2^(8*k+10) := by
    rw [hc, show 8*k+10 = 2*(4*k+5) by omega, pow_mul, pow_mul]
    norm_num
  refine attained_of (by simp [hc]) a.signs a.is_sign ?_ ?_
  · have p := a.per_even h.even
    rw [hs,h.val,h.base] at p
    rw [show 8*k+11 = 8*k+10+1 by omega, pow_succ _ (8*k+10)]
    linarith only [p]
  · rw [Tile.det_signs, hs, h.charge, h.det, sub_zero, mul_one,
      show 8*k+11 = 8*k+10+1 by omega, pow_succ _ (8*k+10)]

theorem center : Attained 11 2048 := by
  simpa using coreC.attain 0 (by simp)

theorem panels (b : ℕ) (hb : 2 ≤ b) : Attained (8*b+11) (2^(8*b+11)) := by
  have h : HaveFrame b := by
    simpa [Nat.sub_add_cancel hb] using frames (b-2)
  obtain ⟨γ,_,_,hc,A,hA⟩ := h
  exact (hA.around coreC).attain b (by simp [hc]; omega)

end WangH2

namespace WangH2
open Finset

/- Size 19 with |per| = |det| = 2^18 uses BT1 and BT2 with modified marked
columns together with an upper-triangular six-row block B19_3. -/
def uT1' : Fin 6 → ℤ := fun i => bitAt 8 i.val
def uT2' : Fin 6 → ℤ := fun i => bitAt 22 i.val

def B19_3 : Board (Fin 6) := bits [7, 26, 12, 56, 16, 32]
def u19_3 : Fin 6 → ℤ := fun i => bitAt 21 i.val
def L19_3 : List (Fin 6) := [0, 1, 2, 3, 4, 5]
def p19_3 : Fin 6 → ℤ := ![1, 0, 0, 1, 0, 0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem dataT1' : fast BT1 uT1' LT1 [0,1,2,3,4,5] =
    ([7,88,228,218,90,16,1],
     [9,51,79,48,12,1]) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem dataT2' : fast BT2 uT2' LT2 [0,1,2,3,4,5] =
    ([11,118,300,281,110,18,1],
     [56,306,433,223,45,3]) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem data19_3 : fast B19_3 u19_3 L19_3 [0,1,2,3,4,5] =
    ([1,24,91,114,59,13,1],
     [11,90,173,120,33,3]) := by decide +kernel

def tT1' : Tile (Fin 6) where
  B := BT1
  u := uT1'
  L := LT1
  p := pT1
  nodup := by decide
  full := by decide
  board := by decide +kernel
  col := by decide
  row := by decide +kernel

def tT2' : Tile (Fin 6) where
  B := BT2
  u := uT2'
  L := LT2
  p := pT2
  nodup := by decide
  full := by decide
  board := by decide +kernel
  col := by decide
  row := by decide +kernel

def tB19_3 : Tile (Fin 6) where
  B := B19_3
  u := u19_3
  L := L19_3
  p := p19_3
  nodup := by decide
  full := by decide
  board := by decide +kernel
  col := by decide
  row := by decide +kernel

theorem detT1' : tT1'.det = -1 := detT1
theorem detT2' : tT2'.det = -1 := detT2

theorem det19_3 : tB19_3.det = 1 := by
  have h : (Matrix.of B19_3).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    change B19_3 i j = 0
    have hlt : ∀ a b : Fin 6, b < a → B19_3 a b = 0 := by decide +kernel
    exact hlt i j hij
  change (Matrix.of B19_3).det = 1
  rw [Matrix.det_of_isUpperTriangular h]
  exact prod_eq_one fun i _ => by fin_cases i <;> decide +kernel

theorem statT1' : tT1'.weight = -1 ∧ tT1'.charge = 1 := by decide +kernel
theorem statT2' : tT2'.weight = -1 ∧ tT2'.charge = 2 := by decide +kernel
theorem stat19_3 : tB19_3.weight = -1 ∧ tB19_3.charge = 1 := by decide +kernel

theorem pmT1' (x : ℤ) : tT1'.P x = fall [7,88,228,218,90,16,1] x ∧
    tT1'.M x = fall [9,51,79,48,12,1] x := by
  exact fast_univ BT1 uT1' LT1 [0,1,2,3,4,5] _ _ (by decide) (by decide) dataT1' x

theorem pmT2' (x : ℤ) : tT2'.P x = fall [11,118,300,281,110,18,1] x ∧
    tT2'.M x = fall [56,306,433,223,45,3] x := by
  exact fast_univ BT2 uT2' LT2 [0,1,2,3,4,5] _ _ (by decide) (by decide) dataT2' x

theorem pm19_3 (x : ℤ) : tB19_3.P x = fall [1,24,91,114,59,13,1] x ∧
    tB19_3.M x = fall [11,90,173,120,33,3] x := by
  exact fast_univ B19_3 u19_3 L19_3 [0,1,2,3,4,5] _ _ (by decide) (by decide) data19_3 x

theorem per_shift_neg2 {α : Type} [DecidableEq α] [Fintype α]
    (a : Tile α) (G : ℤ → ℤ) (hs : Stable G) (h0 : G 0 = -2)
    (he : ∀ x, 8 * (x * (a.P (x-1) + a.M (x-1))) = G x + G (x+1)) :
    2 * a.signs.permanent = -(-2 : ℤ)^(Fintype.card α+1) := by
  let L : List (α ⊕ Unit) := Sum.inr () :: a.L.map Sum.inl
  have hn : L.Nodup := List.nodup_cons.mpr ⟨by simp, a.nodup.map Sum.inl_injective⟩
  have hf : ∀ i, i ∈ L := by rintro (i|⟨⟩) <;> simp [L,a.full]
  have hl : L.length = Fintype.card α + 1 := by
    simpa [L] using congrArg Nat.succ a.len.symm
  have e : ∀ x, 8 * rook (border a.B a.u) L univ x = G x + G (x+1) := by
    intro x
    dsimp only [L]
    rw [border_formula]
    exact he x
  have h := rook_eval _ _ _ (full_length _ hn hf) 8 G hs e
  rw [ways_permanent _ _ hn hf, hl, h0] at h
  unfold Tile.signs
  linarith only [h]

def triple19 := tT1'.product (tT2'.product tB19_3)

def horner (p : List ℤ) (x : ℤ) : ℤ := p.foldr (fun a y => a + x*y) 0

theorem stable_horner (p : List ℤ) : Stable (horner p) := by
  induction p with
  | nil => intro m x y _; exact Int.ModEq.refl 0
  | cons a p ih =>
    intro m x y e
    exact (Int.ModEq.refl a).add (e.mul (ih e))

def aux19 : ℤ → ℤ := horner
  [-2, 93760292, -400660, -152433748, -4640115, 84837860, -12370370, -4289656,
   -11942342, 11017664, -5083062, 2294784, -1041152, 374468, -103872, 23960, -4697, 720, -74, 4]

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 4096 in
theorem shift19 (x : ℤ) :
    8 * (x * (triple19.P (x-1) + triple19.M (x-1))) = aux19 x + aux19 (x+1) := by
  simp only [triple19, Tile.prod_P, Tile.prod_M, sub_add_cancel, pmT1', pmT2', pm19_3,
    fall, aux19, horner, List.foldr_cons, List.foldr_nil]
  ring

theorem exceptional19 : Attained 19 262144 := by
  refine attained_of (by simp) triple19.signs triple19.is_sign ?_ ?_
  · have hs : Stable aux19 := stable_horner _
    have hp := per_shift_neg2 triple19 aux19 hs (by decide) shift19
    norm_num at hp
    linarith only [hp]
  · rw [Tile.det_signs]
    simp only [triple19, Tile.prod_det, Tile.prod_charge, Tile.prod_weight, detT1',
      detT2', det19_3, statT1'.2, statT2'.2, statT2'.1, stat19_3]
    norm_num

end WangH2

open WangH2

theorem OMA.solution : OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R3.H1 := by
  intro b
  match b with
  | 0 =>
    obtain ⟨A,hs,hp,hd⟩ := center
    exact ⟨A,hs,by rw [hp]; norm_num,by rw [hd]; norm_num⟩
  | 1 =>
    obtain ⟨A,hs,hp,hd⟩ := exceptional19
    exact ⟨A,hs,by rw [hp]; norm_num,by rw [hd]; norm_num⟩
  | b+2 =>
    obtain ⟨A,hs,hp,hd⟩ := panels (b+2) (by omega)
    exact ⟨A,hs,by rw [hp, abs_of_nonneg (by positivity)]; simp [show b+2 ≠ 1 by omega],
      by rw [hd, abs_of_nonneg (by positivity)]; simp [show b+2 ≠ 1 by omega]⟩
