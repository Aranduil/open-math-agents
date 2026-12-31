import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H3_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H3.R2.H2.R1.H2.R1.H1.R1.H3
-- Credit: @waltcf
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b8de3aceb84e68bea2dea6658e7a6b715771b1a/proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H2.R1.H2.lean (Apache-2.0; its glue and search for nine speeds mod 10p, from its line 28 on, ported here to ten speeds mod 22p by exact substitutions)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d85f97a44c11c99ea0118933b528bf8e323ece3e/proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H3.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/336309 (proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H3.R1.H1.lean: the kernel search srch and its soundness lemmas)
-- Source: the packed counting bounds and the ratio symmetry follow proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H2.R1.H4.lean
-- Source: the prime sieve is due to M. Rosenfeld (arXiv:2512.01912) and T. Trakulthongchai (arXiv:2511.22427)
-- Ten speeds, sieve mod 22p: p = 499, classes [5, 10)


section CanonSection

/-!
# Canonical rescue lemma (Lonely Runner, ten speeds, prime 11)

For digits e : Fin 10 → ZMod 11 with at least one zero and at least one nonzero entry,
there are α, β with α * e i - β * (i+1) avoiding both 0 and -1 for every i.

Proof: put k i = i+1 and s i = e i / k i. If no (α, β) works, then for every γ outside
S = image s the ten nonzero values k i * (γ - s i) cover all ten units, so their product
is -1 (Wilson); with ∏ k i = 10! = -1 this gives ∏ (γ - s i) = 1 off S, and 0 on S.
Summing over all γ, the monic degree-10 polynomial sums to -1 (power sums vanish below
degree 10), so 11 - |S| = -1 in ZMod 11, i.e. |S| = 1. Then all s i agree, which
contradicts having both a zero and a nonzero digit.
-/

open Finset Polynomial

namespace LRCanon

instance fact11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩

theorem sum_prod_sub (s : Fin 10 → ZMod 11) :
    ∑ γ : ZMod 11, ∏ i, (γ - s i) = -1 := by
  set p : (ZMod 11)[X] := ∏ i, (X - C (s i)) with hp_def
  have hmon : ∀ i ∈ (univ : Finset (Fin 10)), (X - C (s i)).Monic :=
    fun i _ => monic_X_sub_C (s i)
  have hmonic : p.Monic := monic_prod_of_monic _ _ hmon
  have hdeg : p.natDegree = 10 := by
    rw [hp_def, natDegree_prod_of_monic _ _ hmon]
    simp
  have heval : ∀ γ, ∏ i, (γ - s i) = ∑ j ∈ range 11, p.coeff j * γ ^ j := by
    intro γ
    rw [← eval_eq_sum_range' (by omega : p.natDegree < 11), hp_def, eval_prod]
    simp
  simp_rw [heval]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_range_succ]
  have hzero : ∀ j ∈ range 10, p.coeff j * ∑ γ : ZMod 11, γ ^ j = 0 := by
    intro j hj
    rw [FiniteField.sum_pow_lt_card_sub_one (ZMod 11) j (by rw [ZMod.card]; simpa using hj),
      mul_zero]
  rw [Finset.sum_eq_zero hzero, zero_add]
  have hc : p.coeff 10 = 1 := by
    rw [← hdeg]; exact hmonic.coeff_natDegree
  rw [hc, one_mul]
  decide

theorem prod_k : ∏ i : Fin 10, ((i.val + 1 : ℕ) : ZMod 11) = -1 := by decide

theorem prod_units : ∏ x ∈ (univ : Finset (ZMod 11)).erase 0, x = -1 := by decide

theorem k_ne_zero : ∀ i : Fin 10, ((i.val + 1 : ℕ) : ZMod 11) ≠ 0 := by decide

theorem card_fact : ∀ c < 11, ((11 - c : ℕ) : ZMod 11) = -1 → c = 1 := by decide

/-- If ten nonzero values cover all nonzero residues, their product is -1. -/
theorem prod_of_cover (v : Fin 10 → ZMod 11) (hv0 : ∀ i, v i ≠ 0)
    (hcov : ∀ a : ZMod 11, a ≠ 0 → ∃ i, v i = a) : ∏ i, v i = -1 := by
  have himg : univ.image v = (univ : Finset (ZMod 11)).erase 0 := by
    ext a
    simp only [mem_image, mem_univ, true_and, mem_erase, and_true]
    constructor
    · rintro ⟨i, rfl⟩; exact hv0 i
    · intro ha; exact hcov a ha
  have hcard : (univ.image v).card = (univ : Finset (Fin 10)).card := by
    rw [himg, card_erase_of_mem (mem_univ _)]
    simp
  have hinj : Set.InjOn v (univ : Finset (Fin 10)) := card_image_iff.mp hcard
  calc ∏ i, v i = ∏ x ∈ univ.image v, x :=
        (prod_image (f := fun x : ZMod 11 => x) hinj).symm
    _ = -1 := by rw [himg, prod_units]

theorem canon_rescue (e : Fin 10 → ZMod 11)
    (hz : ∃ i, e i = 0) (hnz : ∃ i, e i ≠ 0) :
    ∃ α β : ZMod 11, ∀ i : Fin 10,
      α * e i - β * ((i.val + 1 : ℕ) : ZMod 11) ≠ 0 ∧
      α * e i - β * ((i.val + 1 : ℕ) : ZMod 11) ≠ -1 := by
  by_contra H
  push Not at H
  set k : Fin 10 → ZMod 11 := fun i => ((i.val + 1 : ℕ) : ZMod 11) with hk_def
  have hk : ∀ i, k i ≠ 0 := k_ne_zero
  set s : Fin 10 → ZMod 11 := fun i => e i * (k i)⁻¹ with hs_def
  have he : ∀ i, e i = s i * k i := by
    intro i; simp only [hs_def]; rw [mul_assoc, inv_mul_cancel₀ (hk i), mul_one]
  set S := univ.image s with hS_def
  -- Step 2: off S the product is 1
  have hoff : ∀ γ, γ ∉ S → ∏ i, (γ - s i) = 1 := by
    intro γ hγ
    have hγi : ∀ i, γ - s i ≠ 0 := by
      intro i h
      apply hγ
      rw [sub_eq_zero] at h
      rw [h]; exact mem_image_of_mem s (mem_univ i)
    set v : Fin 10 → ZMod 11 := fun i => k i * (γ - s i) with hv_def
    have hv0 : ∀ i, v i ≠ 0 := fun i => mul_ne_zero (hk i) (hγi i)
    have hcov : ∀ a : ZMod 11, a ≠ 0 → ∃ i, v i = a := by
      intro a ha
      obtain ⟨i, hi⟩ := H a⁻¹ (γ * a⁻¹)
      refine ⟨i, ?_⟩
      have hA : a⁻¹ * e i - γ * a⁻¹ * k i = -(a⁻¹ * v i) := by
        rw [he i]; simp only [hv_def]; ring
      have hA0 : a⁻¹ * e i - γ * a⁻¹ * k i ≠ 0 := by
        rw [hA, neg_ne_zero]; exact mul_ne_zero (inv_ne_zero ha) (hv0 i)
      have h1 := hi hA0
      rw [hA, neg_inj] at h1
      have := congrArg (fun x => a * x) h1
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, mul_one] at this
      exact this
    have hprod := prod_of_cover v hv0 hcov
    simp only [hv_def] at hprod
    rw [prod_mul_distrib] at hprod
    have hk' : ∏ i, k i = -1 := prod_k
    rw [hk'] at hprod
    have := congrArg (fun x => -x) hprod
    simp only [neg_mul, one_mul, neg_neg] at this
    exact this
  have hon : ∀ γ, γ ∈ S → ∏ i, (γ - s i) = 0 := by
    intro γ hγ
    obtain ⟨i, -, hi⟩ := mem_image.mp hγ
    exact prod_eq_zero (mem_univ i) (by rw [hi, sub_self])
  -- Step 3: count
  have hsum := sum_prod_sub s
  have hind : ∀ γ, ∏ i, (γ - s i) = if γ ∉ S then 1 else 0 := by
    intro γ
    by_cases hγ : γ ∈ S
    · rw [if_neg (not_not.mpr hγ)]; exact hon γ hγ
    · rw [if_pos hγ]; exact hoff γ hγ
  simp_rw [hind] at hsum
  rw [sum_boole] at hsum
  have hfilt : ({x ∈ (univ : Finset (ZMod 11)) | x ∉ S}) = Sᶜ := by
    ext x; simp
  rw [hfilt, card_compl, ZMod.card] at hsum
  have hS1 : 1 ≤ S.card := card_pos.mpr (univ_nonempty.image s)
  have hS10 : S.card ≤ 10 := by
    calc S.card ≤ (univ : Finset (Fin 10)).card := card_image_le
      _ = 10 := by simp
  have hc1 : S.card = 1 := card_fact S.card (by omega) hsum
  obtain ⟨c, hc⟩ := card_eq_one.mp hc1
  have hsc : ∀ i, s i = c := by
    intro i
    have : s i ∈ S := mem_image_of_mem s (mem_univ i)
    rw [hc] at this
    exact mem_singleton.mp this
  -- Step 4
  obtain ⟨i0, hi0⟩ := hz
  obtain ⟨i1, hi1⟩ := hnz
  have h0 : s i0 = 0 := by simp only [hs_def]; rw [hi0, zero_mul]
  have h1 : s i1 ≠ 0 := by
    simp only [hs_def]; exact mul_ne_zero hi1 (inv_ne_zero (hk i1))
  exact h1 (by rw [hsc i1, ← hsc i0, h0])

end LRCanon

end CanonSection


/-!
Time lemma for the ten-speed Lonely Runner engine (times mod 22p).

For p > 55 and parameters (α, β) in ZMod 11, the single time
tm p α β = 2p·u + ε, with u = (α - β).val and ε in 1..11 congruent to 2p·β,
puts every speed y whose residue mod 2p is a small k in 1..10 into the window
[2p, 20p] mod 22p, as soon as α·y - β·k is neither 0 nor -1 in ZMod 11.
-/

namespace LRTime

/-- The offset ε in 1..11, congruent to 2p·β mod 11 (it is 11 when 2p·β = 0). -/
def eps (p : ℕ) (β : ZMod 11) : ℕ :=
  if ((2 * p : ℕ) : ZMod 11) * β = 0 then 11 else (((2 * p : ℕ) : ZMod 11) * β).val

/-- The time `2p*u + ε` for the parameters `(α, β)`, with `u = (α - β).val`. -/
def tm (p : ℕ) (α β : ZMod 11) : ℕ := 2 * p * (α - β).val + eps p β

lemma eps_pos (p : ℕ) (β : ZMod 11) : 1 ≤ eps p β := by
  unfold eps
  split_ifs with h
  · norm_num
  · rw [Nat.one_le_iff_ne_zero]
    intro h'
    exact h ((ZMod.val_eq_zero _).1 h')

lemma eps_le (p : ℕ) (β : ZMod 11) : eps p β ≤ 11 := by
  unfold eps
  split_ifs with h
  · exact le_refl _
  · exact le_of_lt (ZMod.val_lt _)

lemma eps_cast (p : ℕ) (β : ZMod 11) :
    ((eps p β : ℕ) : ZMod 11) = ((2 * p : ℕ) : ZMod 11) * β := by
  unfold eps
  split_ifs with h
  · rw [h]
    exact ZMod.natCast_self 11
  · exact ZMod.natCast_zmod_val _

lemma mod_helper (p A r : ℕ) (hr : r < 2 * p) :
    (2 * p * A + r) % (22 * p) = 2 * p * (A % 11) + r := by
  have hA := Nat.div_add_mod A 11
  have h11 : A % 11 < 11 := Nat.mod_lt _ (by norm_num)
  have e : 2 * p * A + r = (2 * p * (A % 11) + r) + 22 * p * (A / 11) := by
    calc 2 * p * A + r = 2 * p * (11 * (A / 11) + A % 11) + r := by rw [hA]
    _ = (2 * p * (A % 11) + r) + 22 * p * (A / 11) := by ring
  rw [e, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have : 2 * p * (A % 11) ≤ 2 * p * 10 := Nat.mul_le_mul_left _ (by omega)
  omega

lemma tm_mul (p : ℕ) (α β : ZMod 11) (y k t : ℕ) (hyt : y = 2 * p * t + k) :
    tm p α β * y = 2 * p * ((α - β).val * y + eps p β * t) + eps p β * k := by
  unfold tm
  generalize (α - β).val = u
  generalize eps p β = e
  subst hyt
  ring

lemma key_cast (p : ℕ) (α β : ZMod 11) (y k t : ℕ) (hyt : y = 2 * p * t + k) :
    ((((α - β).val * y + eps p β * t) % 11 : ℕ) : ZMod 11)
      = α * (y : ZMod 11) - β * (k : ZMod 11) := by
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val,
    eps_cast]
  have hy' : (y : ZMod 11) = 2 * (p : ZMod 11) * (t : ZMod 11) + (k : ZMod 11) := by
    rw [hyt]
    push_cast
    ring
  rw [hy']
  push_cast
  ring

theorem time_window (p : ℕ) (hp : 55 < p) (hp11 : ¬ (11 ∣ p)) (α β : ZMod 11)
    (y k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 10) (hy : y % (2 * p) = k)
    (h0 : α * (y : ZMod 11) - β * (k : ZMod 11) ≠ 0)
    (h1 : α * (y : ZMod 11) - β * (k : ZMod 11) ≠ -1) :
    2 * p ≤ tm p α β * y % (22 * p) ∧ tm p α β * y % (22 * p) ≤ 20 * p := by
  -- Neither 11 ∤ p nor 1 ≤ k is needed for this bound.
  clear hp11 hk1
  have hyt : y = 2 * p * (y / (2 * p)) + k := by
    conv_lhs => rw [← Nat.div_add_mod y (2 * p)]
    rw [hy]
  rw [tm_mul p α β y k (y / (2 * p)) hyt]
  have hε1 := eps_pos p β
  have hε11 := eps_le p β
  have hεk : eps p β * k ≤ 110 := by
    calc eps p β * k ≤ 11 * 10 := Nat.mul_le_mul hε11 hk
    _ = 110 := by norm_num
  rw [mod_helper p _ _ (by omega)]
  have hc := key_cast p α β y k (y / (2 * p)) hyt
  have hf11 : ((α - β).val * y + eps p β * (y / (2 * p))) % 11 < 11 :=
    Nat.mod_lt _ (by norm_num)
  generalize ((α - β).val * y + eps p β * (y / (2 * p))) % 11 = f at hc hf11 ⊢
  have hf0 : f ≠ 0 := by
    rintro rfl
    apply h0
    rw [← hc]
    simp
  have hf10 : f ≠ 10 := by
    rintro rfl
    apply h1
    rw [← hc]
    decide
  have hf1 : 1 ≤ f := by omega
  have hf9 : f ≤ 9 := by omega
  constructor
  · have : 2 * p * 1 ≤ 2 * p * f := Nat.mul_le_mul_left _ hf1
    omega
  · have : 2 * p * f ≤ 2 * p * 9 := Nat.mul_le_mul_left _ hf9
    omega

end LRTime


/-!
# A kernel-evaluable digit-cover checker with a union bound

Candidates `c < N` (`N ≤ 254`), positions `i < 10`, digits `d`. `K[i][d]` is the set of candidates killed by digit `d`
at position `i`, in lane encoding (candidate `c` is bit `8 * c`). `coverOK N K A lo hi nrm = true` certifies that every
admissible digit vector `e` (digits in `A[i]`, number of zeros in `[lo, hi]`, normalized if `nrm`) leaves a candidate
that no position kills: `coverOK_sound`, or `Covered` via `covered_of_coverOK`. `covered_split` and
`covered_split11` assemble a claim from claims with one digit fixed, so a large search can be cut into several
kernel checks (each check has its own kernel cache).

The search is a depth-first search over positions `0..9` with the rules: more than `hi` zeros: true; all positions
placed: true iff fewer than `lo` zeros or a candidate is alive; no candidate alive: false; union bound (sum over the
remaining positions of the largest kill count of an allowed digit is below the number of live candidates): true;
otherwise all children must succeed (while no nonzero digit is placed, only digits `0` and `1` if `nrm`).
The union bound is evaluated lazily: a node gets its parent row maxima as upper bounds, tests their sum first, then
replaces them by its own row maxima one row at a time; the pruning decision is the same as with the plain bound.

Search state: the set `U` of live candidates, stored with candidate `c` at bit `64 + 8 * c` and a 32-bit path tag in
bits `0..31` (bits `32..63` are zero). The tag only spreads the kernel cache hashes of the states (Lean hashes a
natural number literal by its value mod `2 ^ 64`); it plays no role in the logic.
-/

namespace LRCover

/-! ## The checker -/

/-- force `x` to a literal and pass it on -/
def fc {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ x)

/-- the largest kill count `(U &&& p.1) % 255` over the entries `p` of a row -/
def rmax (U : Nat) (r : List (Nat × Nat × Nat × Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun p _ ih => Nat.add ih (Nat.sub (Nat.mod (Nat.land U p.1) 255) ih)) r

/-- the union bound: the sum of the row maxima -/
def bnd (U : Nat) (rs : List (List (Nat × Nat × Nat × Nat))) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun r _ ih => Nat.add (rmax U r) ih) rs

/-- the sum of a list -/
def sumL (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun b _ ih => Nat.add b ih) l

/-- the row maxima of the rows -/
def mapR (U : Nat) (rs : List (List (Nat × Nat × Nat × Nat))) : List Nat :=
  List.rec (motive := fun _ => List Nat) List.nil (fun r _ ih => List.cons (rmax U r) ih) rs

/-- refine the row bounds `pm` one row at a time: `pre` = sum of the fresh maxima so far, `post` = sum of the
bounds still to replace; true as soon as the total drops below `n` -/
def refine (U n : Nat) (rs : List (List (Nat × Nat × Nat × Nat))) : List Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Nat → Nat → Bool) (fun _ _ _ => false)
    (fun r _ ih pm pre post =>
      Bool.rec (motive := fun _ => Bool)
        (ih (List.rec (motive := fun _ => List Nat) List.nil (fun _ bs _ => bs) pm) (Nat.add pre (rmax U r))
          (Nat.sub post (List.rec (motive := fun _ => Nat) 0 (fun b _ _ => b) pm)))
        true (Nat.blt (Nat.add (Nat.add pre (rmax U r)) (Nat.sub post (List.rec (motive := fun _ => Nat) 0 (fun b _ _ => b) pm))) n)) rs

/-- the search over the remaining rows; a row entry is `(kill mask, update mask, tag, digit)`; `pm` bounds the
row maxima from above -/
def go (lo hi : Nat) (nrm : Bool) (rs : List (List (Nat × Nat × Nat × Nat))) : Nat → Nat → Bool → List Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool → List Nat → Bool)
    (fun U z _ _ => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (Bool.not (Nat.beq (Nat.shiftRight U 64) 0)) true (Nat.blt z lo))
      true (Nat.blt hi z))
    (fun r rs ih U z seen pm =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool)
              (List.rec (motive := fun _ => Bool) true
                (fun p _ ih2 => Bool.rec (motive := fun _ => Bool) false ih2
                   (Bool.rec (motive := fun _ => Bool)
                      (fc (Nat.xor (Nat.land U p.2.1) p.2.2.1) fun U' =>
                        ih U' (Nat.add z (Bool.toNat (Nat.beq p.2.2.2 0))) (Bool.or seen (Bool.not (Nat.beq p.2.2.2 0)))
                          (mapR U rs))
                      true
                      (Bool.and nrm (Bool.and (Bool.not seen) (Nat.ble 2 p.2.2.2))))) r)
              true (refine U (Nat.mod (Nat.shiftRight U 64) 255) (List.cons r rs) pm 0 (sumL pm)))
            true (Nat.blt (sumL pm) (Nat.mod (Nat.shiftRight U 64) 255)))
          false (Nat.beq (Nat.mod (Nat.shiftRight U 64) 255) 0))
        true (Nat.blt hi z))
    rs

/-- all candidates `c < N`, lane encoding -/
def full (N : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.lor ih (Nat.pow 256 k)) N

/-- the row entry of digit `d` at position `i` (`F` = all candidates, `kr` = the kill masks of the position) -/
def tup (F : Nat) (kr : List Nat) (i d : Nat) : Nat × Nat × Nat × Nat :=
  (Nat.lor (Nat.shiftLeft (kr.getD d 0) 64) (Nat.shiftLeft (Nat.mod (i * 16 + d + 1) 4294967296) 32),
   Nat.lor (Nat.lor (Nat.shiftLeft (Nat.xor F (Nat.land F (kr.getD d 0))) 64)
     (Nat.shiftLeft (Nat.mod (i * 16 + d + 2000) 4294967296) 32)) 4294967295,
   Nat.mod ((i * 16 + d + 1) * 2654435761) 4294967296, d)

/-- the row of position `i`: one entry per allowed digit -/
def mkRow (F : Nat) (kr : List Nat) (i : Nat) (ds : List Nat) : List (Nat × Nat × Nat × Nat) :=
  ds.map (tup F kr i)

def rowsOf (F : Nat) (K A : List (List Nat)) : List (List (Nat × Nat × Nat × Nat)) :=
  (List.range 10).map fun i => mkRow F (K.getD i []) i (A.getD i [])

/-- the checker -/
def coverOK (N : Nat) (K A : List (List Nat)) (lo hi : Nat) (nrm : Bool) : Bool :=
  Bool.and (Nat.ble N 254) (fc (full N) fun F =>
    go lo hi nrm (rowsOf F K A) (Nat.shiftLeft F 64) 0 false (mapR (Nat.shiftLeft F 64) (rowsOf F K A)))

/-! ## Specification -/

/-- the number of zero digits -/
def zc (e : Fin 10 → ℕ) : ℕ := (Finset.univ.filter fun i => e i = 0).card

/-- the first nonzero digit, if any, is `1` -/
def Normalized (e : Fin 10 → ℕ) : Prop := ∀ i : Fin 10, (∀ j : Fin 10, j < i → e j = 0) → e i ≤ 1

/-! ## Soundness -/

/-! ### Lane encoding -/

/-- `U` is a set of candidates below `N` in lane encoding -/
def VL (N U : ℕ) : Prop := ∀ b, U.testBit b = true → b % 8 = 0 ∧ b < 8 * N

/-- the candidates of `U` -/
def lanes (N U : ℕ) : Finset ℕ := (Finset.range N).filter fun c => U.testBit (8 * c) = true

theorem sum_rep : ∀ (n U : ℕ), VL n U → U = ∑ c ∈ lanes n U, 256 ^ c := by
  intro n
  induction n with
  | zero =>
    intro U hU
    have h0 : U = 0 := Nat.zero_of_testBit_eq_false fun i => by
      cases h : U.testBit i
      · rfl
      · have := (hU i h).2; omega
    subst h0; simp [lanes]
  | succ n ih =>
    intro U hU
    have hV : VL n (U % 2 ^ (8 * n)) := by
      intro b hb
      rw [Nat.testBit_mod_two_pow] at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact ⟨(hU b hb.2).1, hb.1⟩
    have hlt : U / 2 ^ (8 * n) < 2 ^ 1 := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [Nat.testBit_div_two_pow]
      cases h : U.testBit (i + 8 * n)
      · rfl
      · have := hU _ h; omega
    have h0 : (U / 2 ^ (8 * n)).testBit 0 = U.testBit (8 * n) := by
      rw [Nat.testBit_div_two_pow, Nat.zero_add]
    have hW : U / 2 ^ (8 * n) = if U.testBit (8 * n) = true then 1 else 0 := by
      rw [Nat.testBit_zero] at h0
      generalize U / 2 ^ (8 * n) = x at hlt h0
      norm_num at hlt
      by_cases h : U.testBit (8 * n) = true
      · rw [if_pos h]; rw [h] at h0; simp at h0; omega
      · rw [if_neg h]; simp only [Bool.not_eq_true] at h; rw [h] at h0; simp at h0; omega
    have e1 := Nat.mod_add_div U (2 ^ (8 * n))
    have e2 := ih _ hV
    have e3 : lanes n (U % 2 ^ (8 * n)) = lanes n U := by
      unfold lanes
      apply Finset.filter_congr
      intro c hc
      rw [Finset.mem_range] at hc
      rw [Nat.testBit_mod_two_pow]
      have : 8 * c < 8 * n := by omega
      simp [this]
    have e4 : (256 : ℕ) ^ n = 2 ^ (8 * n) := by rw [pow_mul]; norm_num
    rw [e3] at e2
    have e5 : lanes (n + 1) U = if U.testBit (8 * n) = true then insert n (lanes n U) else lanes n U := by
      unfold lanes
      rw [Finset.range_add_one, Finset.filter_insert]
    rw [e5]
    by_cases h : U.testBit (8 * n) = true
    · rw [if_pos h, Finset.sum_insert (by simp [lanes]), e4, ← e2]
      rw [hW, if_pos h] at e1
      omega
    · rw [if_neg h, ← e2]
      rw [hW, if_neg h] at e1
      omega

theorem mod_card {N U : ℕ} (hN : N ≤ 254) (hU : VL N U) : U % 255 = (lanes N U).card := by
  have h1 := sum_rep N U hU
  have h2 : (lanes N U).card ≤ N := by
    calc (lanes N U).card ≤ (Finset.range N).card := Finset.card_filter_le _ _
      _ = N := Finset.card_range N
  calc U % 255 = (∑ c ∈ lanes N U, 256 ^ c) % 255 := congrArg (· % 255) h1
    _ = (∑ c ∈ lanes N U, 256 ^ c % 255) % 255 := Finset.sum_nat_mod _ _ _
    _ = (∑ c ∈ lanes N U, 1) % 255 := by
        congr 1
        apply Finset.sum_congr rfl
        intro c _
        rw [Nat.pow_mod]
        norm_num
    _ = (lanes N U).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        exact Nat.mod_eq_of_lt (by omega)

/-! ### Tagged states -/

/-- a search state: bits `32..63` clear, candidates below `N` at bits `64 + 8 * c` -/
def St (N U : ℕ) : Prop := (∀ b, 32 ≤ b → b < 64 → U.testBit b = false) ∧ VL N (U >>> 64)

/-- the live candidates of a state -/
def S (N U : ℕ) : Finset ℕ := lanes N (U >>> 64)

/-- a row entry: the kill mask has no bit below `32`, the update mask clears exactly the killed candidates, the tag
is below `2 ^ 32` -/
def GoodT (N : ℕ) (p : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (∀ b, b < 32 → p.1.testBit b = false) ∧
  (∀ c, c < N → p.2.1.testBit (64 + 8 * c) = !p.1.testBit (64 + 8 * c)) ∧ p.2.2.1 < 2 ^ 32

theorem mem_S {N U c : ℕ} : c ∈ S N U ↔ c < N ∧ U.testBit (64 + 8 * c) = true := by
  simp [S, lanes, Nat.testBit_shiftRight]

theorem kill_count {N U : ℕ} {p : ℕ × ℕ × ℕ × ℕ} (hN : N ≤ 254) (hU : St N U) (hp : GoodT N p) :
    (U &&& p.1) % 255 = ((S N U).filter fun c => p.1.testBit (64 + 8 * c) = true).card := by
  set X := U &&& p.1 with hXdef
  have hlow : ∀ b, b < 64 → X.testBit b = false := by
    intro b hb
    rw [hXdef, Nat.testBit_land]
    by_cases h32 : b < 32
    · rw [hp.1 b h32, Bool.and_false]
    · rw [hU.1 b (by omega) hb, Bool.false_and]
  have hX : X = (X >>> 64) * 2 ^ 64 := by
    rw [← Nat.shiftLeft_eq]
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hb : b < 64
    · rw [hlow b hb]; simp; omega
    · have : 64 + (b - 64) = b := by omega
      rw [this]; simp; omega
  have hVX : VL N (X >>> 64) := by
    intro j hj
    rw [Nat.testBit_shiftRight, hXdef, Nat.testBit_land, Bool.and_eq_true] at hj
    exact hU.2 j (by rw [Nat.testBit_shiftRight]; exact hj.1)
  have h1 : X % 255 = (X >>> 64) % 255 := by
    conv_lhs => rw [hX]
    rw [Nat.mul_mod]
    norm_num
  rw [h1, mod_card hN hVX]
  congr 1
  ext c
  simp only [lanes, S, Finset.mem_filter, Finset.mem_range, Nat.testBit_shiftRight, hXdef, Nat.testBit_land,
    Bool.and_eq_true]
  tauto

theorem child {N U : ℕ} {p : ℕ × ℕ × ℕ × ℕ} (hU : St N U) (hp : GoodT N p) :
    St N ((U &&& p.2.1) ^^^ p.2.2.1) ∧
      S N ((U &&& p.2.1) ^^^ p.2.2.1) = (S N U).filter fun c => p.1.testBit (64 + 8 * c) = false := by
  have hR : ∀ b, 32 ≤ b → p.2.2.1.testBit b = false := fun b hb =>
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hp.2.2 (Nat.pow_le_pow_right (by norm_num) hb))
  have hb : ∀ b, 32 ≤ b → ((U &&& p.2.1) ^^^ p.2.2.1).testBit b = (U.testBit b && p.2.1.testBit b) := by
    intro b h
    rw [Nat.testBit_xor, Nat.testBit_land, hR b h, Bool.xor_false]
  refine ⟨⟨fun b h1 h2 => by rw [hb b h1, hU.1 b h1 h2, Bool.false_and], ?_⟩, ?_⟩
  · intro j hj
    rw [Nat.testBit_shiftRight, hb _ (by omega), Bool.and_eq_true] at hj
    exact hU.2 j (by rw [Nat.testBit_shiftRight]; exact hj.1)
  · ext c
    simp only [mem_S, Finset.mem_filter]
    constructor
    · rintro ⟨hc, h⟩
      rw [hb _ (by omega), Bool.and_eq_true, hp.2.1 c hc] at h
      simp only [Bool.not_eq_true'] at h
      exact ⟨⟨hc, h.1⟩, h.2⟩
    · rintro ⟨⟨hc, h1⟩, h2⟩
      refine ⟨hc, ?_⟩
      rw [hb _ (by omega), h1, hp.2.1 c hc, h2]
      rfl

theorem count_mono {N U U' : ℕ} {q : ℕ × ℕ × ℕ × ℕ} (hN : N ≤ 254) (hU : St N U) (hU' : St N U')
    (hsub : S N U' ⊆ S N U) (hq : GoodT N q) : (U' &&& q.1) % 255 ≤ (U &&& q.1) % 255 := by
  rw [kill_count hN hU hq, kill_count hN hU' hq]
  exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)

/-! ### The union bound -/

theorem rmax_cons (U : ℕ) (p : ℕ × ℕ × ℕ × ℕ) (r : List (ℕ × ℕ × ℕ × ℕ)) :
    rmax U (p :: r) = rmax U r + ((U &&& p.1) % 255 - rmax U r) := rfl

theorem bnd_cons (U : ℕ) (r : List (ℕ × ℕ × ℕ × ℕ)) (rs : List (List (ℕ × ℕ × ℕ × ℕ))) :
    bnd U (r :: rs) = rmax U r + bnd U rs := rfl

theorem le_rmax (U : ℕ) {p : ℕ × ℕ × ℕ × ℕ} : ∀ {r : List (ℕ × ℕ × ℕ × ℕ)}, p ∈ r → (U &&& p.1) % 255 ≤ rmax U r
  | [], h => absurd h List.not_mem_nil
  | q :: r, h => by
    rw [rmax_cons]
    rcases List.mem_cons.mp h with h | h
    · subst h; omega
    · have := le_rmax U h; omega

theorem rmax_mono {U U' : ℕ} : ∀ {r : List (ℕ × ℕ × ℕ × ℕ)},
    (∀ p ∈ r, (U' &&& p.1) % 255 ≤ (U &&& p.1) % 255) → rmax U' r ≤ rmax U r
  | [], _ => le_refl _
  | q :: r, h => by
    rw [rmax_cons, rmax_cons]
    have h1 := h q List.mem_cons_self
    have h2 := rmax_mono (r := r) fun p hp => h p (List.mem_cons_of_mem _ hp)
    omega

theorem bnd_mono {U U' : ℕ} : ∀ {rs : List (List (ℕ × ℕ × ℕ × ℕ))},
    (∀ r ∈ rs, ∀ p ∈ r, (U' &&& p.1) % 255 ≤ (U &&& p.1) % 255) → bnd U' rs ≤ bnd U rs
  | [], _ => le_refl _
  | r :: rs, h => by
    rw [bnd_cons, bnd_cons]
    have h1 := rmax_mono (h r List.mem_cons_self)
    have h2 := bnd_mono (rs := rs) fun r' hr => h r' (List.mem_cons_of_mem _ hr)
    omega

theorem ub {N : ℕ} (hN : N ≤ 254) {ps : List (ℕ × ℕ × ℕ × ℕ)} {rs : List (List (ℕ × ℕ × ℕ × ℕ))}
    (h2 : List.Forall₂ (· ∈ ·) ps rs) : ∀ U, St N U → (∀ r ∈ rs, ∀ p ∈ r, GoodT N p) →
      (S N U).card ≤ ((S N U).filter fun c => ∀ p ∈ ps, p.1.testBit (64 + 8 * c) = false).card + bnd U rs := by
  induction h2 with
  | nil =>
    intro U _ _
    simp [bnd]
  | @cons p r ps rs hp _ ih =>
    intro U hU hG
    have hGp : GoodT N p := hG r List.mem_cons_self p hp
    obtain ⟨hU', hS'⟩ := child hU hGp
    have hG' : ∀ r' ∈ rs, ∀ q ∈ r', GoodT N q := fun r' hr => hG r' (List.mem_cons_of_mem _ hr)
    have hih := ih _ hU' hG'
    have hsplit := (Finset.card_filter_add_card_filter_not (s := S N U)
      (fun c => p.1.testBit (64 + 8 * c) = true)).symm
    simp only [Bool.not_eq_true] at hsplit
    have hk : ((S N U).filter fun c => p.1.testBit (64 + 8 * c) = true).card = (U &&& p.1) % 255 :=
      (kill_count hN hU hGp).symm
    have hk2 : (U &&& p.1) % 255 ≤ rmax U r := le_rmax U hp
    have hsub : S N ((U &&& p.2.1) ^^^ p.2.2.1) ⊆ S N U := by rw [hS']; exact Finset.filter_subset _ _
    have hbm : bnd ((U &&& p.2.1) ^^^ p.2.2.1) rs ≤ bnd U rs :=
      bnd_mono fun r' hr q hq => count_mono hN hU hU' hsub (hG' r' hr q hq)
    have hf : ((S N ((U &&& p.2.1) ^^^ p.2.2.1)).filter fun c => ∀ q ∈ ps, q.1.testBit (64 + 8 * c) = false) =
        (S N U).filter fun c => ∀ q ∈ p :: ps, q.1.testBit (64 + 8 * c) = false := by
      rw [hS', Finset.filter_filter]
      apply Finset.filter_congr
      intro c _
      simp
    rw [hf, hS'] at hih
    rw [bnd_cons]
    omega

/-! ### The search -/

/-- the number of zero digits of a list of row entries -/
def zcnt (ps : List (ℕ × ℕ × ℕ × ℕ)) : ℕ := (ps.map fun p => (Nat.beq p.2.2.2 0).toNat).sum

/-- normalization of a digit list, given whether a nonzero digit was already placed -/
def NormD : Bool → List ℕ → Prop
  | _, [] => True
  | seen, d :: ds => (seen = false → d ≤ 1) ∧ NormD (seen || !(Nat.beq d 0)) ds

theorem fc_eq {α : Type} (x : ℕ) (f : ℕ → α) : fc x f = f x := rfl

theorem brT (a c : Bool) : (Bool.rec (motive := fun _ => Bool) a true c : Bool) = (c || a) := by cases c <;> rfl

theorem brF (a c : Bool) : (Bool.rec (motive := fun _ => Bool) false a c : Bool) = (c && a) := by cases c <;> rfl

theorem brN (a c : Bool) : (Bool.rec (motive := fun _ => Bool) a false c : Bool) = (!c && a) := by cases c <;> rfl

theorem loop_eq {β : Type} (f : β → Bool) (r : List β) :
    (List.rec (motive := fun _ => Bool) true (fun p _ ih => Bool.rec (motive := fun _ => Bool) false ih (f p)) r : Bool) =
      r.all f := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    show (Bool.rec (motive := fun _ => Bool) false
      (List.rec (motive := fun _ => Bool) true (fun p _ ih => Bool.rec (motive := fun _ => Bool) false ih (f p)) r)
      (f p) : Bool) = _
    rw [brF, ih, List.all_cons]

theorem go_nil (lo hi : ℕ) (nrm : Bool) (U z : ℕ) (seen : Bool) (pm : List ℕ) :
    go lo hi nrm [] U z seen pm = (Nat.blt hi z || (Nat.blt z lo || !(Nat.beq (U >>> 64) 0))) := by
  show (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (Bool.not (Nat.beq (Nat.shiftRight U 64) 0)) true (Nat.blt z lo))
      true (Nat.blt hi z) : Bool) = _
  rw [brT, brT]
  rfl

theorem go_cons (lo hi : ℕ) (nrm : Bool) (r : List (ℕ × ℕ × ℕ × ℕ)) (rs : List (List (ℕ × ℕ × ℕ × ℕ)))
    (U z : ℕ) (seen : Bool) (pm : List ℕ) :
    go lo hi nrm (r :: rs) U z seen pm = (Nat.blt hi z || (!(Nat.beq ((U >>> 64) % 255) 0) &&
      (Nat.blt (sumL pm) ((U >>> 64) % 255) ||
        (refine U ((U >>> 64) % 255) (r :: rs) pm 0 (sumL pm) ||
        r.all fun p => (nrm && (!seen && Nat.ble 2 p.2.2.2)) ||
          go lo hi nrm rs ((U &&& p.2.1) ^^^ p.2.2.1) (z + (Nat.beq p.2.2.2 0).toNat)
            (seen || !(Nat.beq p.2.2.2 0)) (mapR U rs))))) := by
  show (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool)
              (List.rec (motive := fun _ => Bool) true
                (fun p _ ih2 => Bool.rec (motive := fun _ => Bool) false ih2
                   (Bool.rec (motive := fun _ => Bool)
                      (fc (Nat.xor (Nat.land U p.2.1) p.2.2.1) fun U' =>
                        go lo hi nrm rs U' (Nat.add z (Bool.toNat (Nat.beq p.2.2.2 0)))
                          (Bool.or seen (Bool.not (Nat.beq p.2.2.2 0))) (mapR U rs))
                      true
                      (Bool.and nrm (Bool.and (Bool.not seen) (Nat.ble 2 p.2.2.2))))) r)
              true (refine U (Nat.mod (Nat.shiftRight U 64) 255) (List.cons r rs) pm 0 (sumL pm)))
            true (Nat.blt (sumL pm) (Nat.mod (Nat.shiftRight U 64) 255)))
          false (Nat.beq (Nat.mod (Nat.shiftRight U 64) 255) 0))
        true (Nat.blt hi z) : Bool) = _
  simp only [brT, brN, loop_eq, fc_eq]
  rfl

/-! ### Row bounds -/

/-- `pm` bounds the row maxima of `U` from above -/
def RB (U : ℕ) (rs : List (List (ℕ × ℕ × ℕ × ℕ))) (pm : List ℕ) : Prop :=
  List.Forall₂ (fun r b => rmax U r ≤ b) rs pm

theorem sumL_eq (l : List ℕ) : sumL l = l.sum := by
  induction l with
  | nil => rfl
  | cons b l ih => show b + sumL l = _; rw [ih, List.sum_cons]

theorem bnd_le_sum {U : ℕ} {rs : List (List (ℕ × ℕ × ℕ × ℕ))} {pm : List ℕ} (h : RB U rs pm) :
    bnd U rs ≤ pm.sum := by
  induction h with
  | nil => exact le_refl _
  | cons h1 _ ih => rw [bnd_cons, List.sum_cons]; omega

theorem refine_cons (U n : ℕ) (r : List (ℕ × ℕ × ℕ × ℕ)) (rs : List (List (ℕ × ℕ × ℕ × ℕ))) (b : ℕ)
    (bs : List ℕ) (pre post : ℕ) :
    refine U n (r :: rs) (b :: bs) pre post =
      (Nat.blt (pre + rmax U r + (post - b)) n || refine U n rs bs (pre + rmax U r) (post - b)) := by
  show (Bool.rec (motive := fun _ => Bool)
    (refine U n rs (List.rec (motive := fun _ => List Nat) List.nil (fun _ bs _ => bs) (b :: bs)) (Nat.add pre (rmax U r))
      (Nat.sub post (List.rec (motive := fun _ => Nat) 0 (fun b _ _ => b) (b :: bs))))
    true (Nat.blt (Nat.add (Nat.add pre (rmax U r))
      (Nat.sub post (List.rec (motive := fun _ => Nat) 0 (fun b _ _ => b) (b :: bs)))) n) : Bool) = _
  rw [brT]
  rfl

theorem refine_sound {U n : ℕ} {rs : List (List (ℕ × ℕ × ℕ × ℕ))} {pm : List ℕ} (h : RB U rs pm) :
    ∀ pre post, refine U n rs pm pre post = true → post = pm.sum → pre + bnd U rs < n := by
  induction h with
  | nil => intro pre post h; exact absurd h Bool.false_ne_true
  | @cons r b rs bs h1 h2 ih =>
    intro pre post hr hpost
    rw [refine_cons, Bool.or_eq_true, Nat.blt_eq] at hr
    rw [List.sum_cons] at hpost
    have hb := bnd_le_sum h2
    rw [bnd_cons]
    rcases hr with hr | hr
    · omega
    · have := ih _ _ hr (by omega)
      omega

theorem rb_self (U : ℕ) : ∀ rs : List (List (ℕ × ℕ × ℕ × ℕ)), RB U rs (mapR U rs)
  | [] => List.Forall₂.nil
  | _ :: rs => List.Forall₂.cons (le_refl _) (rb_self U rs)

theorem rb_mono {U U' : ℕ} : ∀ {rs : List (List (ℕ × ℕ × ℕ × ℕ))},
    (∀ r ∈ rs, ∀ p ∈ r, (U' &&& p.1) % 255 ≤ (U &&& p.1) % 255) → RB U' rs (mapR U rs)
  | [], _ => List.Forall₂.nil
  | r :: _, h => List.Forall₂.cons (rmax_mono (h r List.mem_cons_self))
      (rb_mono fun r' hr => h r' (List.mem_cons_of_mem _ hr))

theorem blt_false {a b : ℕ} (h : b ≤ a) : Nat.blt a b = false := by
  cases hc : Nat.blt a b
  · rfl
  · rw [Nat.blt_eq] at hc; omega

theorem go_sound {N : ℕ} (hN : N ≤ 254) (lo hi : ℕ) (nrm : Bool) :
    ∀ (rs : List (List (ℕ × ℕ × ℕ × ℕ))) (U z : ℕ) (seen : Bool) (pm : List ℕ), St N U →
      (∀ r ∈ rs, ∀ p ∈ r, GoodT N p) → RB U rs pm →
      go lo hi nrm rs U z seen pm = true → ∀ ps : List (ℕ × ℕ × ℕ × ℕ), List.Forall₂ (· ∈ ·) ps rs →
      lo ≤ z + zcnt ps → z + zcnt ps ≤ hi → (nrm = true → NormD seen (ps.map fun p => p.2.2.2)) →
      ∃ c < N, U.testBit (64 + 8 * c) = true ∧ ∀ p ∈ ps, p.1.testBit (64 + 8 * c) = false := by
  intro rs
  induction rs with
  | nil =>
    intro U z seen pm hU _ _ h ps h2 hlo hhi _
    cases h2
    simp only [zcnt, List.map_nil, List.sum_nil, Nat.add_zero] at hlo hhi
    rw [go_nil, blt_false hhi, blt_false hlo] at h
    simp only [Bool.false_or, Bool.not_eq_true'] at h
    have hne : U >>> 64 ≠ 0 := by
      intro h0
      rw [h0] at h
      simp at h
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hne
    have hv := hU.2 j hj
    refine ⟨j / 8, by omega, ?_, fun p hp => absurd hp List.not_mem_nil⟩
    rw [Nat.testBit_shiftRight] at hj
    have : 64 + 8 * (j / 8) = 64 + j := by omega
    rw [this]
    exact hj
  | cons r rs ih =>
    intro U z seen pm hU hG hpm h ps h2 hlo hhi hnorm
    cases h2 with
    | cons hp hrest =>
    rename_i p ps'
    have hzc : zcnt (p :: ps') = (Nat.beq p.2.2.2 0).toNat + zcnt ps' := by
      simp [zcnt]
    rw [hzc] at hlo hhi
    rw [go_cons, blt_false (by omega)] at h
    simp only [Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
    obtain ⟨_, hcase⟩ := h
    have hcnt : (U >>> 64) % 255 = (S N U).card := mod_card hN hU.2
    have hbound : bnd U (r :: rs) < (U >>> 64) % 255 → ∃ c < N, U.testBit (64 + 8 * c) = true ∧
        ∀ q ∈ p :: ps', q.1.testBit (64 + 8 * c) = false := by
      intro hb
      have hub := ub hN (List.Forall₂.cons hp hrest) U hU hG
      have hpos : 0 < ((S N U).filter fun c => ∀ q ∈ p :: ps', q.1.testBit (64 + 8 * c) = false).card := by
        omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter, mem_S] at hc
      exact ⟨c, hc.1.1, hc.1.2, hc.2⟩
    rcases hcase with hb | hb | hall
    · -- the inherited bounds
      apply hbound
      rw [Nat.blt_eq, sumL_eq] at hb
      have := bnd_le_sum hpm
      omega
    · -- the refined bounds
      apply hbound
      have := refine_sound hpm 0 _ hb (sumL_eq pm)
      omega
    · -- branching
      rw [List.all_eq_true] at hall
      have hch := hall p hp
      have hGp : GoodT N p := hG r List.mem_cons_self p hp
      have hskip : (nrm && (!seen && Nat.ble 2 p.2.2.2)) = false := by
        cases hnrm : nrm
        · rfl
        · cases hs : seen
          · have := (hnorm hnrm)
            simp only [List.map_cons, NormD] at this
            have h1 := this.1 hs
            simp only [Bool.not_false, Bool.true_and]
            cases hc : Nat.ble 2 p.2.2.2
            · rfl
            · rw [Nat.ble_eq] at hc; omega
          · rfl
      rw [hskip, Bool.false_or] at hch
      obtain ⟨hU', hS'⟩ := child hU hGp
      have hG' : ∀ r' ∈ rs, ∀ q ∈ r', GoodT N q := fun r' hr => hG r' (List.mem_cons_of_mem _ hr)
      have hsub : S N ((U &&& p.2.1) ^^^ p.2.2.1) ⊆ S N U := by rw [hS']; exact Finset.filter_subset _ _
      have hpm' : RB ((U &&& p.2.1) ^^^ p.2.2.1) rs (mapR U rs) :=
        rb_mono fun r' hr q hq => count_mono hN hU hU' hsub (hG' r' hr q hq)
      have hnorm' : nrm = true → NormD (seen || !(Nat.beq p.2.2.2 0)) (ps'.map fun p => p.2.2.2) := by
        intro hnrm
        have := hnorm hnrm
        simp only [List.map_cons, NormD] at this
        exact this.2
      obtain ⟨c, hc, hcU, hcps⟩ := ih _ _ _ _ hU' hG' hpm' hch ps' hrest (by omega) (by omega) hnorm'
      have hcS : c ∈ S N ((U &&& p.2.1) ^^^ p.2.2.1) := mem_S.mpr ⟨hc, hcU⟩
      rw [hS', Finset.mem_filter, mem_S] at hcS
      refine ⟨c, hc, hcS.1.2, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with hq | hq
      · subst hq; exact hcS.2
      · exact hcps q hq

/-! ### The data -/

theorem testBit_full : ∀ (N b : ℕ), (full N).testBit b = true ↔ b % 8 = 0 ∧ b < 8 * N := by
  intro N
  induction N with
  | zero => intro b; simp [full]
  | succ N ih =>
    intro b
    have e : Nat.pow 256 N = 2 ^ (8 * N) := by
      show 256 ^ N = 2 ^ (8 * N)
      rw [pow_mul]; norm_num
    show (Nat.lor (full N) (Nat.pow 256 N)).testBit b = true ↔ _
    rw [e]
    show ((full N) ||| 2 ^ (8 * N)).testBit b = true ↔ _
    rw [Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq]
    omega

theorem st_init (N : ℕ) : St N (Nat.shiftLeft (full N) 64) := by
  refine ⟨fun b _ h2 => ?_, fun j hj => ?_⟩
  · show ((full N) <<< 64).testBit b = false
    rw [Nat.testBit_shiftLeft]
    have : ¬ (b ≥ 64) := by omega
    simp [this]
  · change (((full N) <<< 64) >>> 64).testBit j = true at hj
    rw [Nat.shiftLeft_shiftRight] at hj
    exact (testBit_full N j).mp hj

theorem testBit_small {x b : ℕ} (hx : x < 4294967296) (hb : 32 ≤ b) : x.testBit b = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (by
    rw [show (4294967296 : ℕ) = 2 ^ 32 by norm_num]
    exact Nat.pow_le_pow_right (by norm_num) hb))

theorem good_tup {N : ℕ} (kr : List ℕ) (i d : ℕ) : GoodT N (tup (full N) kr i d) := by
  refine ⟨fun b hb => ?_, fun c hc => ?_, Nat.mod_lt _ (by norm_num)⟩
  · show ((kr.getD d 0 <<< 64) ||| (((i * 16 + d + 1) % 4294967296) <<< 32)).testBit b = false
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    have h1 : ¬ (b ≥ 64) := by omega
    have h2 : ¬ (b ≥ 32) := by omega
    simp [h1, h2]
  · have hF : (full N).testBit (8 * c) = true := (testBit_full N _).mpr ⟨by omega, by omega⟩
    have hA : ((i * 16 + d + 1) % 4294967296).testBit (64 + 8 * c - 32) = false :=
      testBit_small (Nat.mod_lt _ (by norm_num)) (by omega)
    have hB : ((i * 16 + d + 2000) % 4294967296).testBit (64 + 8 * c - 32) = false :=
      testBit_small (Nat.mod_lt _ (by norm_num)) (by omega)
    have hC : (4294967295 : ℕ).testBit (64 + 8 * c) = false := testBit_small (by norm_num) (by omega)
    have e64 : 64 + 8 * c - 64 = 8 * c := by omega
    have g64 : (64 + 8 * c ≥ 64) = True := by simp
    have g32 : (64 + 8 * c ≥ 32) = True := by simp; omega
    show (((((full N) ^^^ ((full N) &&& kr.getD d 0)) <<< 64) |||
        (((i * 16 + d + 2000) % 4294967296) <<< 32)) ||| 4294967295).testBit (64 + 8 * c) =
      !(((kr.getD d 0 <<< 64) ||| (((i * 16 + d + 1) % 4294967296) <<< 32)).testBit (64 + 8 * c))
    simp only [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_xor, Nat.testBit_land, e64, hF, hA, hB, hC,
      g64, g32, decide_true, Bool.true_and, Bool.and_false, Bool.or_false]
    cases kr.getD d 0 |>.testBit (8 * c) <;> rfl

/-! ### The main theorem -/

theorem normD_of {l : List ℕ} : ∀ (seen : Bool),
    (seen = false → ∀ i (hi : i < l.length), (∀ j (hj : j < i), l[j] = 0) → l[i] ≤ 1) → NormD seen l := by
  induction l with
  | nil => intro _ _; trivial
  | cons a l ih =>
    intro seen h
    refine ⟨fun hs => h hs 0 (by simp) (fun j hj => absurd hj (Nat.not_lt_zero _)), ?_⟩
    apply ih
    intro hs i hi hj
    have hs1 : seen = false := by cases seen <;> simp_all
    have ha : a = 0 := by
      cases ha : Nat.beq a 0
      · rw [ha] at hs; cases seen <;> simp at hs
      · exact Nat.eq_of_beq_eq_true ha
    have := h hs1 (i + 1) (by simp; omega) (fun j hj' => by
      cases j with
      | zero => simpa using ha
      | succ j => simpa using hj j (by omega))
    simpa using this

theorem beq_toNat (x : ℕ) : (Nat.beq x 0).toNat = if x = 0 then 1 else 0 := by
  by_cases h : x = 0
  · subst h; rfl
  · rw [if_neg h]
    cases hb : Nat.beq x 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

/-- soundness: every admissible digit vector leaves a candidate alive -/
theorem coverOK_sound {N : ℕ} {K A : List (List ℕ)} {lo hi : ℕ} {nrm : Bool}
    (h : coverOK N K A lo hi nrm = true) (e : Fin 10 → ℕ) (hA : ∀ i : Fin 10, e i ∈ A.getD i [])
    (hz : lo ≤ zc e ∧ zc e ≤ hi) (hn : nrm = true → Normalized e) :
    ∃ c < N, ∀ i : Fin 10, ((K.getD i []).getD (e i) 0).testBit (8 * c) = false := by
  have h' : (Nat.ble N 254 && go lo hi nrm (rowsOf (full N) K A) (Nat.shiftLeft (full N) 64) 0 false
      (mapR (Nat.shiftLeft (full N) 64) (rowsOf (full N) K A))) = true := h
  rw [Bool.and_eq_true, Nat.ble_eq] at h'
  obtain ⟨hN, hgo⟩ := h'
  set F := full N with hF
  let ps : List (ℕ × ℕ × ℕ × ℕ) := List.ofFn fun i : Fin 10 => tup F (K.getD i []) i (e i)
  have hlen : ps.length = 10 := List.length_ofFn
  have h2 : List.Forall₂ (· ∈ ·) ps (rowsOf F K A) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [ps, rowsOf], fun i h1 h2 => ?_⟩
    have hi : i < 10 := by simpa [ps] using h1
    simp only [ps, rowsOf, List.get_eq_getElem, List.getElem_ofFn, List.getElem_map, List.getElem_range, mkRow]
    exact List.mem_map_of_mem (hA ⟨i, hi⟩)
  have hG : ∀ r ∈ rowsOf F K A, ∀ p ∈ r, GoodT N p := by
    intro r hr p hp
    simp only [rowsOf, List.mem_map, List.mem_range, mkRow] at hr
    obtain ⟨i, _, rfl⟩ := hr
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hp
    exact good_tup _ _ _
  have hzc : zcnt ps = zc e := by
    simp only [zcnt, ps, List.map_ofFn, List.sum_ofFn, zc, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    exact beq_toNat _
  have hdig : (ps.map fun p => p.2.2.2) = List.ofFn e := by
    simp only [ps, List.map_ofFn]
    rfl
  have hnorm : nrm = true → NormD false (ps.map fun p => p.2.2.2) := by
    intro hnrm
    rw [hdig]
    apply normD_of
    intro _ i hi hj
    rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn]
    apply hn hnrm ⟨i, hi⟩
    intro j hji
    have := hj j.1 hji
    rw [List.getElem_ofFn] at this
    exact this
  obtain ⟨c, hc, _, hall⟩ := go_sound hN lo hi nrm _ _ 0 false _ (st_init N) hG (rb_self _ _) hgo ps h2
    (by rw [hzc]; omega) (by rw [hzc]; omega) hnorm
  refine ⟨c, hc, fun i => ?_⟩
  have hmem : tup F (K.getD i []) i (e i) ∈ ps := List.mem_ofFn.mpr ⟨i, rfl⟩
  have := hall _ hmem
  have e1 : (tup F (K.getD i []) i (e i)).1.testBit (64 + 8 * c) =
      ((K.getD i []).getD (e i) 0).testBit (8 * c) := by
    show (((K.getD i []).getD (e i) 0 <<< 64) ||| (((i * 16 + e i + 1) % 4294967296) <<< 32)).testBit (64 + 8 * c) = _
    have hA' : ((↑i * 16 + e i + 1) % 4294967296).testBit (64 + 8 * c - 32) = false :=
      testBit_small (Nat.mod_lt _ (by norm_num)) (by omega)
    have e64 : 64 + 8 * c - 64 = 8 * c := by omega
    have g64 : (64 + 8 * c ≥ 64) = True := by simp
    simp only [Nat.testBit_lor, Nat.testBit_shiftLeft, e64, hA', g64, decide_true, Bool.true_and, Bool.and_false,
      Bool.or_false]
  rw [← e1]
  exact this

/-! ### The covered claim and case splits -/

/-- the claim certified by `coverOK`: every admissible digit vector leaves a candidate alive -/
def Covered (N : ℕ) (K A : List (List ℕ)) (lo hi : ℕ) (nrm : Bool) : Prop :=
  ∀ e : Fin 10 → ℕ, (∀ i : Fin 10, e i ∈ A.getD i []) → lo ≤ zc e ∧ zc e ≤ hi → (nrm = true → Normalized e) →
    ∃ c < N, ∀ i : Fin 10, ((K.getD i []).getD (e i) 0).testBit (8 * c) = false

theorem covered_of_coverOK {N : ℕ} {K A : List (List ℕ)} {lo hi : ℕ} {nrm : Bool}
    (h : coverOK N K A lo hi nrm = true) : Covered N K A lo hi nrm :=
  fun e hA hz hn => coverOK_sound h e hA hz hn

/-- split the digits of position `i`: one claim per digit `d`, with `A[i] = [d]` -/
theorem covered_split {N : ℕ} {K A : List (List ℕ)} {lo hi : ℕ} {nrm : Bool} (i : ℕ) (hi10 : i < 10)
    (ds : List ℕ) (hds : A.getD i [] = ds) (h : ∀ d ∈ ds, Covered N K (A.set i [d]) lo hi nrm) :
    Covered N K A lo hi nrm := by
  intro e hA hz hn
  have hd : e ⟨i, hi10⟩ ∈ ds := hds ▸ hA ⟨i, hi10⟩
  refine h _ hd e (fun j => ?_) hz hn
  have hlen : i < A.length := by
    by_contra hl
    have h1 : e ⟨i, hi10⟩ ∈ A.getD i [] := hA ⟨i, hi10⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h1
    simp at h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hj : i = (j : ℕ)
  · rw [if_pos hj, if_pos hlen]
    have : j = ⟨i, hi10⟩ := Fin.ext hj.symm
    subst this
    simp
  · rw [if_neg hj, ← List.getD_eq_getElem?_getD]
    exact hA j

/-- `covered_split` when position `i` allows every digit `0..10` -/
theorem covered_split11 {N : ℕ} {K A : List (List ℕ)} {lo hi : ℕ} {nrm : Bool} (i : ℕ) (hi10 : i < 10)
    (hds : A.getD i [] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])
    (h0 : Covered N K (A.set i [0]) lo hi nrm) (h1 : Covered N K (A.set i [1]) lo hi nrm)
    (h2 : Covered N K (A.set i [2]) lo hi nrm) (h3 : Covered N K (A.set i [3]) lo hi nrm)
    (h4 : Covered N K (A.set i [4]) lo hi nrm) (h5 : Covered N K (A.set i [5]) lo hi nrm)
    (h6 : Covered N K (A.set i [6]) lo hi nrm) (h7 : Covered N K (A.set i [7]) lo hi nrm)
    (h8 : Covered N K (A.set i [8]) lo hi nrm) (h9 : Covered N K (A.set i [9]) lo hi nrm)
    (h10 : Covered N K (A.set i [10]) lo hi nrm) : Covered N K A lo hi nrm := by
  refine covered_split i hi10 _ hds ?_
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end LRCover

section NineSection

/-!
Nine-line rescue lemma and general time window (Lonely Runner, ten speeds, prime 11)

Part 1 (namespace LRTime) is a verbatim copy of time_lean/TimeLemma.lean, so that this file
compiles on its own. When the files are assembled into one, drop this copy and keep the
original: Part 2 uses only LRTime.tm, LRTime.eps, eps_pos, eps_le, mod_helper, tm_mul and
key_cast, with the same names and statements.

Part 2 (namespace LRNine):

* nine_rescue: if m j = 0, m i is nonzero for every other i, and e j is nonzero, then some
  (α, β) in ZMod 11 makes α * e i - β * m i avoid both 0 and -1 for every i in Fin 10.
  Proof: put s i = e i / m i for i other than j, and S = the set of these nine slopes.
  If no (α, β) works, then for every γ outside S the ten nonzero values m i * (γ - s i)
  (i other than j) and -e j cover all ten units, so their product is -1 (Wilson). Hence
  P(γ) = ∏ (γ - s i) over the nine i equals κ = (e j * ∏ m i)⁻¹, which is nonzero, off S,
  and 0 on S. Summing P over all of ZMod 11 gives 0 (monic of degree 9 < 10), while the
  count gives (11 - |S|) κ with 1 ≤ |S| ≤ 9, which is nonzero.

* time_window': TimeLemma.time_window for any k with 11 k < 2 p (instead of 1 ≤ k ≤ 10 and
  p > 55): the time LRTime.tm p α β puts y into the window [2p, 20p] mod 22p.
-/

open Finset Polynomial


namespace LRNine



/-- A monic polynomial of degree 9 sums to 0 over ZMod 11. -/
theorem sum_prod_sub9 (t : Fin 9 → ZMod 11) :
    ∑ γ : ZMod 11, ∏ i, (γ - t i) = 0 := by
  set p : (ZMod 11)[X] := ∏ i, (X - C (t i)) with hp_def
  have hmon : ∀ i ∈ (univ : Finset (Fin 9)), (X - C (t i)).Monic :=
    fun i _ => monic_X_sub_C (t i)
  have hdeg : p.natDegree = 9 := by
    rw [hp_def, natDegree_prod_of_monic _ _ hmon]
    simp
  have heval : ∀ γ, ∏ i, (γ - t i) = ∑ j ∈ range 10, p.coeff j * γ ^ j := by
    intro γ
    rw [← eval_eq_sum_range' (by omega : p.natDegree < 10), hp_def, eval_prod]
    simp
  simp_rw [heval]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [FiniteField.sum_pow_lt_card_sub_one (ZMod 11) j (by rw [ZMod.card]; simpa using hj),
    mul_zero]

theorem prod_units : ∏ x ∈ (univ : Finset (ZMod 11)).erase 0, x = -1 := by decide

theorem card_ne : ∀ c < 10, 1 ≤ c → ((11 - c : ℕ) : ZMod 11) ≠ 0 := by decide

/-- If ten nonzero values cover all nonzero residues, their product is -1. -/
theorem prod_of_cover (v : Fin 10 → ZMod 11) (hv0 : ∀ i, v i ≠ 0)
    (hcov : ∀ a : ZMod 11, a ≠ 0 → ∃ i, v i = a) : ∏ i, v i = -1 := by
  have himg : univ.image v = (univ : Finset (ZMod 11)).erase 0 := by
    ext a
    simp only [mem_image, mem_univ, true_and, mem_erase, and_true]
    constructor
    · rintro ⟨i, rfl⟩; exact hv0 i
    · intro ha; exact hcov a ha
  have hcard : (univ.image v).card = (univ : Finset (Fin 10)).card := by
    rw [himg, card_erase_of_mem (mem_univ _)]
    simp
  have hinj : Set.InjOn v (univ : Finset (Fin 10)) := card_image_iff.mp hcard
  calc ∏ i, v i = ∏ x ∈ univ.image v, x :=
        (prod_image (f := fun x : ZMod 11 => x) hinj).symm
    _ = -1 := by rw [himg, prod_units]

theorem nine_rescue (m e : Fin 10 → ZMod 11) (j : Fin 10) (hmj : m j = 0)
    (hm : ∀ i, i ≠ j → m i ≠ 0) (hej : e j ≠ 0) :
    ∃ α β : ZMod 11, ∀ i : Fin 10, α * e i - β * m i ≠ 0 ∧ α * e i - β * m i ≠ -1 := by
  by_contra H
  push Not at H
  set s : Fin 10 → ZMod 11 := fun i => e i * (m i)⁻¹ with hs_def
  have he : ∀ i, i ≠ j → e i = s i * m i := by
    intro i hi; simp only [hs_def]; rw [mul_assoc, inv_mul_cancel₀ (hm i hi), mul_one]
  set t : Fin 9 → ZMod 11 := fun k => s (j.succAbove k) with ht_def
  set M : ZMod 11 := ∏ k : Fin 9, m (j.succAbove k) with hM_def
  have hM : M ≠ 0 := by
    rw [hM_def, Finset.prod_ne_zero_iff]
    intro k _
    exact hm _ (Fin.succAbove_ne j k)
  have hκ : (e j * M)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hej hM)
  set S := univ.image t with hS_def
  -- Off S the nine-factor product equals κ = (e j * M)⁻¹.
  have hoff : ∀ γ, γ ∉ S → ∏ k, (γ - t k) = (e j * M)⁻¹ := by
    intro γ hγ
    have hγk : ∀ k, γ - t k ≠ 0 := by
      intro k h
      apply hγ
      rw [sub_eq_zero] at h
      rw [h]; exact mem_image_of_mem t (mem_univ k)
    set v : Fin 10 → ZMod 11 := fun i => if i = j then -e j else m i * (γ - s i) with hv_def
    have hvj : v j = -e j := by simp [hv_def]
    have hvk : ∀ k, v (j.succAbove k) = m (j.succAbove k) * (γ - t k) := by
      intro k; simp only [hv_def, if_neg (Fin.succAbove_ne j k), ht_def]
    have hv0 : ∀ i, v i ≠ 0 := by
      intro i
      by_cases hij : i = j
      · rw [hij, hvj]; exact neg_ne_zero.mpr hej
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        rw [hvk]; exact mul_ne_zero (hm _ (Fin.succAbove_ne j k)) (hγk k)
    have hcov : ∀ a : ZMod 11, a ≠ 0 → ∃ i, v i = a := by
      intro a ha
      obtain ⟨i, hi⟩ := H a⁻¹ (γ * a⁻¹)
      refine ⟨i, ?_⟩
      have hA : a⁻¹ * e i - γ * a⁻¹ * m i = -(a⁻¹ * v i) := by
        by_cases hij : i = j
        · rw [hij, hvj, hmj]; ring
        · simp only [hv_def, if_neg hij]; rw [he i hij]; ring
      have hA0 : a⁻¹ * e i - γ * a⁻¹ * m i ≠ 0 := by
        rw [hA, neg_ne_zero]; exact mul_ne_zero (inv_ne_zero ha) (hv0 i)
      have h1 := hi hA0
      rw [hA, neg_inj] at h1
      have := congrArg (fun x => a * x) h1
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, mul_one] at this
      exact this
    have hprod := prod_of_cover v hv0 hcov
    rw [Fin.prod_univ_succAbove v j, hvj] at hprod
    simp_rw [hvk] at hprod
    rw [prod_mul_distrib] at hprod
    have h2 : (e j * M) * ∏ k, (γ - t k) = 1 := by
      rw [hM_def]; linear_combination -hprod
    exact eq_inv_of_mul_eq_one_right h2
  have hon : ∀ γ, γ ∈ S → ∏ k, (γ - t k) = 0 := by
    intro γ hγ
    obtain ⟨k, -, hk⟩ := mem_image.mp hγ
    exact prod_eq_zero (mem_univ k) (by rw [hk, sub_self])
  -- Count: the sum is (11 - |S|) κ, but it is also 0.
  have hsum := sum_prod_sub9 t
  have hind : ∀ γ, ∏ k, (γ - t k) = (if γ ∉ S then 1 else 0) * (e j * M)⁻¹ := by
    intro γ
    by_cases hγ : γ ∈ S
    · rw [if_neg (not_not.mpr hγ), zero_mul]; exact hon γ hγ
    · rw [if_pos hγ, one_mul]; exact hoff γ hγ
  simp_rw [hind] at hsum
  rw [← sum_mul, sum_boole] at hsum
  have hfilt : ({x ∈ (univ : Finset (ZMod 11)) | x ∉ S}) = Sᶜ := by
    ext x; simp
  rw [hfilt, card_compl, ZMod.card] at hsum
  have hS1 : 1 ≤ S.card := card_pos.mpr (univ_nonempty.image t)
  have hS9 : S.card ≤ 9 := by
    calc S.card ≤ (univ : Finset (Fin 9)).card := card_image_le
      _ = 9 := by simp
  exact card_ne S.card (by omega) hS1 ((mul_eq_zero.mp hsum).resolve_right hκ)

/-- The time window for any residue k with 11 k < 2 p. -/
theorem time_window' (p : ℕ) (α β : ZMod 11) (y k : ℕ) (hk : 11 * k < 2 * p)
    (hy : y % (2 * p) = k)
    (h0 : α * (y : ZMod 11) - β * (k : ZMod 11) ≠ 0)
    (h1 : α * (y : ZMod 11) - β * (k : ZMod 11) ≠ -1) :
    2 * p ≤ LRTime.tm p α β * y % (22 * p) ∧ LRTime.tm p α β * y % (22 * p) ≤ 20 * p := by
  have hyt : y = 2 * p * (y / (2 * p)) + k := by
    conv_lhs => rw [← Nat.div_add_mod y (2 * p)]
    rw [hy]
  rw [LRTime.tm_mul p α β y k (y / (2 * p)) hyt]
  have hε11 := LRTime.eps_le p β
  have hεk : LRTime.eps p β * k ≤ 11 * k := Nat.mul_le_mul_right k hε11
  rw [LRTime.mod_helper p _ _ (by omega)]
  have hc := LRTime.key_cast p α β y k (y / (2 * p)) hyt
  have hf11 : ((α - β).val * y + LRTime.eps p β * (y / (2 * p))) % 11 < 11 :=
    Nat.mod_lt _ (by norm_num)
  generalize ((α - β).val * y + LRTime.eps p β * (y / (2 * p))) % 11 = f at hc hf11 ⊢
  have hf0 : f ≠ 0 := by
    rintro rfl
    apply h0
    rw [← hc]
    simp
  have hf10 : f ≠ 10 := by
    rintro rfl
    apply h1
    rw [← hc]
    decide
  have hf1 : 1 ≤ f := by omega
  have hf9 : f ≤ 9 := by omega
  constructor
  · have : 2 * p * 1 ≤ 2 * p * f := Nat.mul_le_mul_left _ hf1
    omega
  · have : 2 * p * f ≤ 2 * p * 9 := Nat.mul_le_mul_left _ hf9
    omega

end LRNine
end NineSection



namespace LR11

/-! ### Eleven runners: vocabulary of the sieve mod `22 p` -/

/-- Distance from `y` to the nearest multiple of `p`. -/
def fold (p y : ℕ) : ℕ := min (y % p) (p - y % p)

/-- Time `t` mod `p` is good for the residue `r` at separation `1/11`. -/
def good (p t r : ℕ) : Prop := p ≤ 11 * (t * r % p) ∧ 11 * (t * r % p) ≤ 10 * p

/-- All residues are folded and nonzero. -/
def InRange (p : ℕ) (l : List ℕ) : Prop := ∀ r ∈ l, 1 ≤ r ∧ r ≤ p / 2

/-- The divisibility counts by `2` and `11` allowed by the reduction. -/
def Allowed (ys : List ℕ) : Prop :=
  1 ≤ ys.countP (2 ∣ ·) ∧ ys.countP (2 ∣ ·) ≤ 8 ∧ 1 ≤ ys.countP (11 ∣ ·) ∧ ys.countP (11 ∣ ·) ≤ 4

/-- Some multiple of the speeds mod `22p` is in the middle window. -/
def Win (p : ℕ) (ys : List ℕ) : Prop :=
  ∃ s, ∀ y ∈ ys, 2 * p ≤ s * y % (22 * p) ∧ s * y % (22 * p) ≤ 20 * p

/-! ### Glue: order, scaling, common good times -/

/-- Every speed list with these folded residues and allowed counts has a time mod `22p`. -/
def Lifts (p : ℕ) (rs : List ℕ) : Prop :=
  ∀ ys : List ℕ, ys.map (fold p) = rs → Allowed ys → Win p ys

/-- `Allowed` only depends on the counts for the divisors `2`, `11`. -/
theorem Allowed.congr {ys zs : List ℕ}
    (h : ∀ d, d ∣ 22 → zs.countP (d ∣ ·) = ys.countP (d ∣ ·)) (ha : Allowed ys) : Allowed zs := by
  unfold Allowed at *
  rwa [h 2 (by norm_num), h 11 (by norm_num)]

theorem Allowed.perm {ys zs : List ℕ} (h : ys.Perm zs) (ha : Allowed ys) : Allowed zs :=
  ha.congr fun _ _ => (h.countP_eq _).symm

/-- A map that keeps divisibility by the divisors of `22` keeps the counts. -/
theorem Allowed.map {f : ℕ → ℕ} (hf : ∀ d, d ∣ 22 → ∀ y, d ∣ f y ↔ d ∣ y)
    {ys : List ℕ} (ha : Allowed ys) : Allowed (ys.map f) :=
  ha.congr fun d hd => by
    rw [List.countP_map]; exact List.countP_congr fun y _ => by simp [hf d hd y]

theorem Win.perm {p : ℕ} {ys zs : List ℕ} (h : ys.Perm zs) (hw : Win p ys) : Win p zs := by
  obtain ⟨s, hs⟩ := hw
  exact ⟨s, fun y hy => hs y (h.mem_iff.mpr hy)⟩

theorem Lifts.perm {p : ℕ} (l l' : List ℕ) (h : l.Perm l') (hl : Lifts p l) : Lifts p l' := by
  intro ys hys ha
  subst hys
  obtain ⟨zs, hz, hperm⟩ : ∃ zs : List ℕ, zs.map (fold p) = l ∧ zs.Perm ys := by
    clear hl ha
    induction ys generalizing l with
    | nil => exact ⟨[], by simpa using h.eq_nil.symm, List.Perm.refl _⟩
    | cons y ys ih =>
      have hmem : fold p y ∈ l := h.mem_iff.mpr (by simp)
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hmem
      have h' : (l1 ++ l2).Perm (ys.map (fold p)) := by
        have := (List.perm_middle.symm.trans h)
        simpa using this
      obtain ⟨zs, hz, hp⟩ := ih _ h'
      obtain ⟨z1, z2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp hz
      refine ⟨z1 ++ y :: z2, by simp [h1, h2], ?_⟩
      exact List.perm_middle.trans (hp.cons y)
  exact (hl zs hz (ha.perm hperm.symm)).perm hperm

theorem fold_congr {p a b : ℕ} (h : a % p = b % p) : fold p a = fold p b := by
  unfold fold; rw [h]

theorem fold_eq_or {p y : ℕ} : fold p y = y % p ∨ fold p y = p - y % p := by
  unfold fold; omega

/-- Folding is compatible with multiplication. -/
theorem fold_mul_fold {p : ℕ} (hp : 0 < p) (c y : ℕ) : fold p (c * fold p y) = fold p (c * y) := by
  have hy := Nat.mod_lt y hp
  rcases (fold_eq_or (p := p) (y := y)) with h | h
  · rw [h]; exact fold_congr (by simp [Nat.mul_mod])
  · rw [h]
    have hz : (c * (p - y % p) + c * y) % p = 0 := by
      have e : c * (p - y % p) + c * y = p * (c + c * (y / p)) := by
        have h1 := Nat.div_add_mod y p
        have h2 : p - y % p + y % p = p := by omega
        calc c * (p - y % p) + c * y = c * (p - y % p) + c * (p * (y / p) + y % p) := by rw [h1]
          _ = c * (p - y % p + y % p) + c * (p * (y / p)) := by ring
          _ = p * (c + c * (y / p)) := by rw [h2]; ring
      rw [e]; exact Nat.mul_mod_right _ _
    unfold fold
    have a1 := Nat.mod_lt (c * (p - y % p)) hp
    have a2 := Nat.mod_lt (c * y) hp
    rw [Nat.add_mod] at hz
    generalize c * (p - y % p) % p = u at *
    generalize c * y % p = v at *
    rcases Nat.lt_or_ge (u + v) p with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hz
      have : u = 0 := by omega
      have : v = 0 := by omega
      simp_all
    · have : (u + v) % p = u + v - p := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega

/-- Scaling: a unit `c` mod `p` lifts to a unit mod `22p`. -/
theorem Lifts.scale {p : ℕ} (hp : p.Prime) (h11 : 11 < p) (c : ℕ) (l : List ℕ)
    (h : Lifts p (l.map fun r => fold p (c * r))) : Lifts p l := by
  have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have h11' : Nat.Coprime p 11 := (Nat.coprime_primes hp (by norm_num)).mpr (by omega)
  have hcop : Nat.Coprime p 22 := by simpa using Nat.Coprime.mul_right h2 h11'
  obtain ⟨d, hd1, hd2⟩ := Nat.chineseRemainder hcop c 1
  have hcop10 : Nat.Coprime 22 d := by
    have : Nat.gcd d 22 = Nat.gcd 1 22 := hd2.gcd_eq
    rw [Nat.Coprime, Nat.gcd_comm, this]; rfl
  intro ys hys ha
  have key : Win p (ys.map (d * ·)) := by
    apply h
    · subst hys
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro y _
      simp only [Function.comp]
      rw [fold_mul_fold hp.pos]
      exact fold_congr (Nat.ModEq.mul_right y hd1)
    · exact ha.map fun e he y => (hcop10.coprime_dvd_left he).dvd_mul_left
  obtain ⟨s, hs⟩ := key
  refine ⟨s * d, fun y hy => ?_⟩
  have := hs (d * y) (List.mem_map_of_mem hy)
  rwa [← mul_assoc] at this

/-- A common good time mod `p` gives the time `22t` mod `22p`. -/
theorem Lifts.time {p : ℕ} (hp : 0 < p) (t : ℕ) (l : List ℕ) (h : ∀ r ∈ l, good p t r) :
    Lifts p l := by
  intro ys hys _
  refine ⟨22 * t, fun y hy => ?_⟩
  have hg := h (fold p y) (by rw [← hys]; exact List.mem_map_of_mem hy)
  have e : 22 * t * y % (22 * p) = 22 * (t * y % p) := by
    rw [mul_assoc, Nat.mul_mod_mul_left]
  rw [e]
  have hf := fold_mul_fold hp t y
  unfold good at hg
  have a1 := Nat.mod_lt (t * y) hp
  have a2 := Nat.mod_lt (t * fold p y) hp
  unfold fold at hf hg a2
  generalize t * min (y % p) (p - y % p) % p = u at *
  generalize t * y % p = v at *
  omega

theorem card_filter_ofFn (y : Fin 10 → ℕ) (d : ℕ) :
    (List.ofFn y).countP (d ∣ ·) = (Finset.univ.filter (fun i : Fin 10 => d ∣ y i)).card := by
  have e : List.ofFn y = [y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7, y 8, y 9] := rfl
  have h : (Finset.univ.filter (fun i : Fin 10 => d ∣ y i)).card =
      (if d ∣ y 0 then 1 else 0) + (if d ∣ y 1 then 1 else 0) + (if d ∣ y 2 then 1 else 0) +
      (if d ∣ y 3 then 1 else 0) + (if d ∣ y 4 then 1 else 0) + (if d ∣ y 5 then 1 else 0) +
      (if d ∣ y 6 then 1 else 0) + (if d ∣ y 7 then 1 else 0) + (if d ∣ y 8 then 1 else 0) +
      (if d ∣ y 9 then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl
  rw [h, e]
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
  ring

/-- The statement of the sieve at one prime. -/
def PrimeCase (p : ℕ) : Prop :=
  ∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 →
    ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10,
        2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p

/-- If every list of ten folded residues lifts, the sieve statement holds at `p`. -/
theorem primeCase_of_lifts {p : ℕ}
    (h : ∀ l : List ℕ, l.length = 10 → InRange p l → Lifts p l) : PrimeCase p := by
  intro a h0 hmono h8 y hy c1 c2 c3 c4
  have hr : ∀ i, 1 ≤ a i ∧ a i ≤ p / 2 := fun i =>
    ⟨h0 ▸ hmono (Fin.zero_le i), (hmono (Fin.le_last i)).trans h8⟩
  have hl := h (List.ofFn a) (by simp)
    (by intro r hr'; obtain ⟨i, rfl⟩ := (List.mem_ofFn' a r).mp hr'; exact hr i)
  obtain ⟨s, hs⟩ := hl (List.ofFn y)
    (by
      rw [List.map_ofFn]
      congr 1
      funext i
      simp only [Function.comp, fold, hy i]
      have := hr i
      omega)
    (by unfold Allowed; simp only [card_filter_ofFn]; exact ⟨c1, c2, c3, c4⟩)
  exact ⟨s, fun i => hs (y i) ((List.mem_ofFn' y (y i)).mpr ⟨i, rfl⟩)⟩

/-! ### Discrete logarithms: `i` stands for the residue `g ^ i % p` -/

/-- One bit for every value of `fold p (g ^ i) - 1`, `i < n`. -/
def genMask (p g n : ℕ) : ℕ :=
  Nat.rec 0 (fun i acc => Nat.lor acc (Nat.pow 2 (Nat.pred (fold p (Nat.mod (Nat.pow g i) p))))) n

/-- The powers `g ^ i`, `i < p / 2`, reach every nonzero residue up to sign, and `g ^ (p / 2) = ±1`. -/
def genOK (p g : ℕ) : Bool :=
  Nat.beq (genMask p g (p / 2)) (Nat.sub (Nat.pow 2 (p / 2)) 1) && Nat.beq (fold p (g ^ (p / 2) % p)) 1

theorem genMask_spec (p g : ℕ) : ∀ (n r : ℕ), (genMask p g n).testBit r = true →
    ∃ i < n, fold p (g ^ i % p) - 1 = r
  | 0, r, h => by
    change (0 : ℕ).testBit r = true at h
    rw [Nat.zero_testBit] at h; exact absurd h (by decide)
  | n + 1, r, h => by
    change (genMask p g n ||| 2 ^ (fold p (g ^ n % p) - 1)).testBit r = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i, hi, e⟩ := genMask_spec p g n r h
      exact ⟨i, by omega, e⟩
    · rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact ⟨n, by omega, h⟩

/-- The logarithm `k` is bad at time `1`. -/
def badLog (p g k : ℕ) : Prop := ¬ good p 1 (g ^ k % p)

/-- What the search engine proves, in log coordinates, for an abstract predicate. -/
def LogSearchSpec (p g : ℕ) (lift : List ℕ → Bool) : Prop :=
  ∀ P : List ℕ → Prop,
    (∀ l l' : List ℕ, l.Perm l' → P l → P l') →
    (∀ c l, P (l.map fun i => (i + c) % (p / 2)) → P l) →
    (∀ t l, t < p / 2 → (∀ i ∈ l, ¬ badLog p g ((i + t) % (p / 2))) → P l) →
    (∀ l, l.length = 10 → (∀ i ∈ l, i < p / 2) → lift l = true → P l) →
    ∀ l : List ℕ, l.length = 10 → (∀ i ∈ l, i < p / 2) → P l

/-- What the lift engine proves, in log coordinates. -/
def LogLiftSpec (p g : ℕ) (lift : List ℕ → Bool) : Prop :=
  ∀ ls : List ℕ, ls.length = 10 → (∀ i ∈ ls, i < p / 2) → lift ls = true →
    ∀ ys : List ℕ, ys.map (· % p) = ls.map (fun i => g ^ i % p) → Allowed ys → Win p ys

theorem fold_mod (p y : ℕ) : fold p (y % p) = fold p y := fold_congr (Nat.mod_mod _ _)

/-- `good` only depends on the folded product. -/
theorem good_iff {p t r t' r' : ℕ} (hp : 0 < p) (h : fold p (t * r) = fold p (t' * r')) :
    good p t r ↔ good p t' r' := by
  have a1 := Nat.mod_lt (t * r) hp
  have a2 := Nat.mod_lt (t' * r') hp
  unfold fold at h
  unfold good
  generalize t * r % p = u at *
  generalize t' * r' % p = v at *
  omega

theorem fold_mul_congr {p a b c d : ℕ} (hp : 0 < p) (h1 : fold p a = fold p b)
    (h2 : fold p c = fold p d) : fold p (a * c) = fold p (b * d) := by
  rw [← fold_mul_fold hp a c, h2, fold_mul_fold hp, mul_comm a d, ← fold_mul_fold hp d a, h1,
    fold_mul_fold hp, mul_comm]

theorem fold_one {p : ℕ} (h3 : 3 < p) : fold p 1 = 1 := by
  unfold fold; rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Exponents may be reduced mod `p / 2` under `fold`. -/
theorem fold_pow_mod {p g : ℕ} (h3 : 3 < p) (hg : fold p (g ^ (p / 2)) = 1) (k : ℕ) :
    fold p (g ^ (k % (p / 2))) = fold p (g ^ k) := by
  have hp : 0 < p := by omega
  have hq : ∀ q, fold p ((g ^ (p / 2)) ^ q) = 1 := by
    intro q
    induction q with
    | zero => simpa using fold_one h3
    | succ q ih =>
      rw [pow_succ, fold_mul_congr hp (b := 1) (d := 1) (by rw [ih, fold_one h3])
        (by rw [hg, fold_one h3]), one_mul, fold_one h3]
  conv_rhs => rw [← Nat.div_add_mod k (p / 2), pow_add, pow_mul]
  rw [fold_mul_congr hp (b := 1) (d := g ^ (k % (p / 2))) (by rw [hq, fold_one h3]) rfl, one_mul]

/-- Reflect `y` mod `22p` when that is needed to reach the residue `r`. -/
def toward (p r y : ℕ) : ℕ := if y % p = r then y else 22 * p * (y + 1) - y

theorem toward_spec {p : ℕ} (hp : 0 < p) (r y : ℕ) :
    toward p r y = y ∨ toward p r y + y = 22 * p * (y + 1) := by
  unfold toward
  split
  · exact Or.inl rfl
  · right
    have : y ≤ 22 * p * (y + 1) := by nlinarith
    omega

theorem toward_mod {p r y : ℕ} (hp : 0 < p) (hr : r < p) (h : fold p y = fold p r) :
    toward p r y % p = r := by
  by_cases hy : y % p = r
  · simp only [toward, hy, if_true]
  · have h2 : toward p r y + y = 22 * p * (y + 1) := by
      have : y ≤ 22 * p * (y + 1) := by nlinarith
      simp only [toward, hy, if_false]; omega
    have hz : (toward p r y + y) % p = 0 := by
      rw [h2, show 22 * p * (y + 1) = p * (22 * (y + 1)) by ring]; exact Nat.mul_mod_right _ _
    rw [Nat.add_mod] at hz
    have a1 := Nat.mod_lt (toward p r y) hp
    have a2 := Nat.mod_lt y hp
    unfold fold at h
    rw [Nat.mod_eq_of_lt hr] at h
    generalize toward p r y % p = u at *
    generalize y % p = v at *
    rcases Nat.lt_or_ge (u + v) p with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hz; omega
    · have : (u + v) % p = u + v - p := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega

theorem toward_dvd {p : ℕ} (hp : 0 < p) (r y : ℕ) {d : ℕ} (hd : d ∣ 22) :
    d ∣ toward p r y ↔ d ∣ y := by
  rcases toward_spec hp r y with h | h
  · rw [h]
  · have hdv : d ∣ toward p r y + y := by
      rw [h, mul_assoc]; exact hd.mul_right _
    exact ⟨fun h1 => (Nat.dvd_add_right h1).mp hdv, fun h1 => (Nat.dvd_add_left h1).mp hdv⟩

theorem toward_win {p : ℕ} (hp : 0 < p) (r s y : ℕ)
    (h : 2 * p ≤ s * toward p r y % (22 * p) ∧ s * toward p r y % (22 * p) ≤ 20 * p) :
    2 * p ≤ s * y % (22 * p) ∧ s * y % (22 * p) ≤ 20 * p := by
  rcases toward_spec hp r y with e | e
  · rwa [e] at h
  · have hz : (s * toward p r y + s * y) % (22 * p) = 0 := by
      rw [← mul_add, e, show s * (22 * p * (y + 1)) = 22 * p * (s * (y + 1)) by ring]
      exact Nat.mul_mod_right _ _
    rw [Nat.add_mod] at hz
    have a1 := Nat.mod_lt (s * toward p r y) (show 0 < 22 * p by omega)
    have a2 := Nat.mod_lt (s * y) (show 0 < 22 * p by omega)
    generalize s * toward p r y % (22 * p) = u at *
    generalize s * y % (22 * p) = v at *
    rcases Nat.lt_or_ge (u + v) (22 * p) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hz; omega
    · have : (u + v) % (22 * p) = u + v - 22 * p := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega

/-- Counts and windows survive a pointwise choice of signs. -/
theorem signs {p : ℕ} (hp : 0 < p) : ∀ (rs ys : List ℕ), (∀ r ∈ rs, r < p) →
    ys.map (fold p) = rs.map (fold p) → ∃ zs : List ℕ, zs.map (· % p) = rs ∧
      (∀ d, d ∣ 22 → zs.countP (d ∣ ·) = ys.countP (d ∣ ·)) ∧ (Win p zs → Win p ys) := by
  suffices H : ∀ (rs ys : List ℕ), (∀ r ∈ rs, r < p) → ys.map (fold p) = rs.map (fold p) →
      ∃ zs : List ℕ, zs.map (· % p) = rs ∧
        (∀ d, d ∣ 22 → zs.countP (d ∣ ·) = ys.countP (d ∣ ·)) ∧
        ∀ s, (∀ z ∈ zs, 2 * p ≤ s * z % (22 * p) ∧ s * z % (22 * p) ≤ 20 * p) →
          ∀ y ∈ ys, 2 * p ≤ s * y % (22 * p) ∧ s * y % (22 * p) ≤ 20 * p by
    intro rs ys h1 h2
    obtain ⟨zs, a, b, d⟩ := H rs ys h1 h2
    exact ⟨zs, a, b, fun ⟨s, hs⟩ => ⟨s, d s hs⟩⟩
  intro rs
  induction rs with
  | nil =>
    intro ys _ h
    have : ys = [] := by simpa using h
    subst this
    exact ⟨[], rfl, fun _ _ => rfl, fun _ h => h⟩
  | cons r rs ih =>
    intro ys hr h
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨zs, a, b, d⟩ := ih ys (fun x hx => hr x (List.mem_cons_of_mem _ hx)) h.2
      refine ⟨toward p r y :: zs, ?_, ?_, ?_⟩
      · rw [List.map_cons, a, toward_mod hp (hr r (by simp)) h.1]
      · intro e he
        simp only [List.countP_cons, b e he, toward_dvd hp r y he]
      · intro s hs x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact toward_win hp r s x (hs _ (by simp))
        · exact d s (fun z hz => hs z (List.mem_cons_of_mem _ hz)) x hx

/-- Search and lift in log coordinates give the leaf at one prime. -/
theorem prime_case11 {p g : ℕ} (hp : p.Prime) (h11 : 11 < p) (hg : genOK p g = true)
    {lift : List ℕ → Bool} (hB : LogLiftSpec p g lift) (hA : LogSearchSpec p g lift) :
    PrimeCase p := by
  have h3 : 3 < p := by omega
  have hpos := hp.pos
  rw [genOK, Bool.and_eq_true] at hg
  obtain ⟨hmask, hper'⟩ := hg
  have hper : fold p (g ^ (p / 2)) = 1 := by rw [← fold_mod]; exact Nat.eq_of_beq_eq_true hper'
  have hsurj : ∀ r < p / 2, ∃ i < p / 2, fold p (g ^ i % p) - 1 = r := by
    intro r hr
    apply genMask_spec
    rw [Nat.eq_of_beq_eq_true hmask]
    change (2 ^ (p / 2) - 1).testBit r = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hr
  let res : ℕ → ℕ := fun i => g ^ i % p
  have hshift : ∀ i c, fold p (res ((i + c) % (p / 2))) = fold p (g ^ c * fold p (res i)) := by
    intro i c
    simp only [res]
    rw [fold_mod, fold_pow_mod h3 hper, fold_mul_fold hpos, pow_add, mul_comm (g ^ c)]
    exact fold_mul_congr hpos (fold_mod p _).symm rfl
  have main := hA (fun l => Lifts p (l.map fun i => fold p (res i)))
    (fun l l' h hl => Lifts.perm _ _ (h.map _) hl)
    (fun c l hl => by
      apply Lifts.scale hp h11 (g ^ c)
      rw [List.map_map] at hl ⊢
      have e : ((fun i => fold p (res i)) ∘ fun i => (i + c) % (p / 2)) =
          ((fun r => fold p (g ^ c * r)) ∘ fun i => fold p (res i)) := by
        funext i; exact hshift i c
      rwa [e] at hl)
    (fun t l _ hl => by
      apply Lifts.time hpos (g ^ t)
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      have := not_not.mp (hl i hi)
      refine (good_iff hpos ?_).mp this
      rw [one_mul]
      exact (hshift i t).trans (by rw [fold_mul_fold hpos]))
    (fun l h1 h2 h ys hys ha => by
      obtain ⟨zs, a, b, d⟩ := signs hpos (l.map res) ys
        (by intro r hr; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr; exact Nat.mod_lt _ hpos)
        (by rw [hys, List.map_map]; rfl)
      apply d
      exact hB l h1 h2 h zs a (ha.congr b))
  apply primeCase_of_lifts
  intro l hl hr
  have hlog : ∀ l : List ℕ, InRange p l →
      ∃ ls : List ℕ, (∀ i ∈ ls, i < p / 2) ∧ ls.map (fun i => fold p (res i)) = l := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], by simp, rfl⟩
    | cons r l ih =>
      intro h
      obtain ⟨ls, h1, h2⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      obtain ⟨a1, a2⟩ := h r (by simp)
      obtain ⟨i, hi, e⟩ := hsurj (r - 1) (by omega)
      refine ⟨i :: ls, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hi
        · exact h1 x hx
      · rw [List.map_cons, h2]
        have hne : fold p (g ^ i % p) ≠ 0 := by
          intro h0
          have h1 : fold p (g ^ (p / 2)) = 0 := by
            have hz : g ^ i % p = 0 := by
              have := Nat.mod_lt (g ^ i) hpos
              unfold fold at h0; rw [Nat.mod_mod] at h0; omega
            have hd : p ∣ g ^ (p / 2) :=
              dvd_trans (Nat.dvd_of_mod_eq_zero hz) (pow_dvd_pow g hi.le)
            unfold fold; rw [Nat.mod_eq_zero_of_dvd hd]; simp
          omega
        congr 1
        simp only [res]; omega
  obtain ⟨ls, h1, h2⟩ := hlog l hr
  have := main ls (by rw [← hl, ← h2, List.length_map]) h1
  rwa [h2] at this

/-! ### Packed 8-bit lanes -/

/-- `n` lanes of eight bits, lane `i` holding `f i`. -/
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, f i * 256 ^ i

/-- A set of indices below `n` as 0/1 lanes. -/
def enc (n : ℕ) (S : ℕ → Bool) : ℕ := pk n fun i => (S i).toNat

theorem pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = pk n f + f n * 256 ^ n :=
  Finset.sum_range_succ _ _

theorem pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : pk n f = pk n g :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n fun i => f i + g i := by
  simp only [pk, ← Finset.sum_add_distrib, Nat.add_mul]

theorem pk_lt {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 256) : pk n f < 256 ^ n := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have h1 := ih fun i hi => hf i (by omega)
    have h2 := hf n (by omega)
    rw [pk_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_right (256 ^ n) (Nat.le_of_lt_succ h2)]

theorem pow256 (n : ℕ) : 256 ^ n = 2 ^ (8 * n) := by rw [pow_mul]; norm_num

/-- Bits of packed lanes; anything above the lanes does not matter. -/
theorem pk_testBit {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 256) (q : ℕ) {i r : ℕ} (hi : i < n)
    (hr : r < 8) : (pk n f + 256 ^ n * q).testBit (8 * i + r) = (f i).testBit r := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    have e : pk (n + 1) f + 256 ^ (n + 1) * q = pk n f + 256 ^ n * (f n + 256 * q) := by
      rw [pk_succ, pow_succ]; ring
    rw [e]
    rcases Nat.lt_or_ge i n with h | h
    · exact ih (fun a ha => hf a (by omega)) _ h
    · obtain rfl : i = n := by omega
      rw [Nat.add_comm, pow256,
        Nat.testBit_two_pow_mul_add _ (by rw [← pow256]; exact pk_lt fun a ha => hf a (by omega)),
        if_neg (by omega), Nat.add_sub_cancel_left, show f i + 256 * q = 2 ^ 8 * q + f i by ring,
        Nat.testBit_two_pow_mul_add _ (hf i (by omega)), if_pos hr]

theorem toNat_lt (b : Bool) : b.toNat < 256 := by cases b <;> decide

theorem toNat_testBit (b : Bool) (r : ℕ) : b.toNat.testBit r = (decide (r = 0) && b) := by
  cases b
  · simp
  · change (1 : ℕ).testBit r = _
    rw [Bool.and_true, Bool.eq_iff_iff, Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq]

theorem enc_lt (n : ℕ) (S : ℕ → Bool) : enc n S < 256 ^ n := pk_lt fun _ _ => toNat_lt _

theorem enc_testBit (n : ℕ) (S : ℕ → Bool) (m : ℕ) :
    (enc n S).testBit m = (decide (m % 8 = 0) && decide (m / 8 < n) && S (m / 8)) := by
  rcases Nat.lt_or_ge (m / 8) n with h | h
  · have := pk_testBit (f := fun i => (S i).toNat) (fun _ _ => toNat_lt _) 0 h
      (Nat.mod_lt m (by norm_num : 0 < 8))
    rw [Nat.mul_zero, Nat.add_zero, Nat.div_add_mod] at this
    unfold enc
    rw [this, toNat_testBit]; simp [h]
  · rw [Nat.testBit_lt_two_pow]
    · simp [Nat.not_lt.mpr h]
    · refine lt_of_lt_of_le (enc_lt n S) ?_
      rw [pow256]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem enc_bit {n : ℕ} (S : ℕ → Bool) {i : ℕ} (hi : i < n) : (enc n S).testBit (8 * i) = S i := by
  rw [enc_testBit, show 8 * i % 8 = 0 by omega, show 8 * i / 8 = i by omega]; simp [hi]

theorem enc_congr {n : ℕ} {S T : ℕ → Bool} (h : ∀ i < n, S i = T i) : enc n S = enc n T :=
  pk_congr fun i hi => by rw [h i hi]

/-- Masking a set with any number only reads the lowest bit of each lane. -/
theorem enc_and (n : ℕ) (S : ℕ → Bool) (X : ℕ) :
    enc n S &&& X = enc n fun i => S i && X.testBit (8 * i) := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [Nat.testBit_and, enc_testBit, enc_testBit]
  by_cases h : m % 8 = 0
  · rw [show 8 * (m / 8) = m by omega, Bool.and_assoc]
  · simp [h]

theorem enc_xor (n : ℕ) (S T : ℕ → Bool) : enc n S ^^^ enc n T = enc n fun i => S i ^^ T i := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [Nat.testBit_xor, enc_testBit, enc_testBit, enc_testBit]
  cases decide (m % 8 = 0) <;> cases decide (m / 8 < n) <;> simp

theorem enc_eq_zero {n : ℕ} {S : ℕ → Bool} : enc n S = 0 ↔ ∀ i < n, S i = false := by
  constructor
  · intro h i hi
    rw [← enc_bit S hi, h, Nat.zero_testBit]
  · intro h
    rw [enc_congr (T := fun _ => false) h]; simp [enc, pk]

/-- Removing a subset is subtraction. -/
theorem enc_sub {n : ℕ} {S T : ℕ → Bool} (h : ∀ i < n, T i = true → S i = true) :
    enc n S - enc n T = enc n fun i => S i && !T i := by
  have : enc n S = (enc n fun i => S i && !T i) + enc n T := by
    unfold enc; rw [pk_add]
    refine pk_congr fun i hi => ?_
    have := h i hi
    cases hS : S i <;> cases hT : T i <;> simp_all
  omega

theorem enc_single {n b : ℕ} (hb : b < n) : enc n (fun i => decide (i = b)) = 256 ^ b := by
  unfold enc pk
  rw [Finset.sum_eq_single b]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr hb) h

theorem enc_sub_single {n : ℕ} {S : ℕ → Bool} {b : ℕ} (hb : b < n) (hS : S b = true) :
    enc n S - 256 ^ b = enc n fun i => S i && !decide (i = b) := by
  rw [← enc_single hb]
  exact enc_sub fun i _ hi => by rw [of_decide_eq_true hi]; exact hS

theorem enc_card {n : ℕ} (hn : n < 255) (S : ℕ → Bool) :
    enc n S % 255 = ((Finset.range n).filter fun i => S i = true).card := by
  have h1 : enc n S ≡ ∑ i ∈ Finset.range n, (S i).toNat [MOD 255] := by
    unfold enc pk
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      refine Nat.ModEq.add (ih (by omega)) ?_
      have : 256 ^ n ≡ 1 ^ n [MOD 255] := Nat.ModEq.pow n (by decide)
      simpa using this.mul_left (S n).toNat
  have h2 : ∑ i ∈ Finset.range n, (S i).toNat = ((Finset.range n).filter fun i => S i = true).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by cases S i <;> rfl
  rw [h1, h2]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (by simp)) hn)

/-- `gcd` with `256 ^ n` finds the least element of a nonempty set. -/
theorem enc_low {n : ℕ} {S : ℕ → Bool} (h : enc n S ≠ 0) :
    ∃ b < n, S b = true ∧ (∀ i < b, S i = false) ∧ Nat.gcd (enc n S) (256 ^ n) = 256 ^ b := by
  have hex : ∃ b, b < n ∧ S b = true := by
    by_contra hc
    apply h
    rw [enc_eq_zero]
    intro i hi
    by_contra hS
    exact hc ⟨i, hi, by simpa using hS⟩
  classical
  let b := Nat.find hex
  obtain ⟨hb, hS⟩ := Nat.find_spec hex
  have hmin : ∀ i < b, S i = false := by
    intro i hi
    by_contra hS'
    exact Nat.find_min hex hi ⟨lt_trans hi hb, by simpa using hS'⟩
  refine ⟨b, hb, hS, hmin, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, enc n S = 256 ^ b * (1 + 2 * u) := by
    have key : ∀ m, b < m → ∃ u, enc m S = 256 ^ b * (1 + 2 * u) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        refine ⟨0, ?_⟩
        unfold enc
        rw [Nat.succ_eq_add_one, pk_succ]
        have : pk b (fun i => (S i).toNat) = 0 := by
          have := enc_eq_zero (n := b) (S := S) |>.mpr hmin
          exact this
        rw [this, show S b = true from hS]; simp
      | succ m hm ih =>
        obtain ⟨u, hu⟩ := ih
        have hm' : b < m := hm
        refine ⟨u + (S m).toNat * 256 ^ (m - b - 1) * 128, ?_⟩
        have e : 256 ^ m = 256 ^ b * (256 ^ (m - b - 1) * 256) := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        have : enc (m + 1) S = enc m S + (S m).toNat * 256 ^ m := pk_succ _ _
        rw [this, hu, e]; ring
    exact key n hb
  have e : 256 ^ n = 256 ^ b * 256 ^ (n - b) := by rw [← pow_add]; congr 1; omega
  rw [hu, e, Nat.gcd_mul_left]
  have : Nat.Coprime (1 + 2 * u) (256 ^ (n - b)) := by
    rw [pow256]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr ⟨u, by ring⟩)
  rw [this.gcd_eq_one, Nat.mul_one]

/-- One period of a two-period word, read after a shift: `γ ((j + n - i) % n)` in lane `j`. -/
theorem shift_bit {n : ℕ} (γ : ℕ → Bool) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ((enc (2 * n) (fun k => γ (k % n)) * 256 ^ i) >>> (8 * n)).testBit (8 * j) =
      γ ((j + n - i) % n) := by
  rw [Nat.testBit_shiftRight, pow256, Nat.mul_comm, Nat.testBit_two_pow_mul]
  rw [show 8 * n + 8 * j - 8 * i = 8 * (j + n - i) by omega, enc_bit _ (by omega)]
  simp; omega

/-- Lanes of a product of two packed words: a convolution, up to multiples of the top. -/
theorem enc_mul (n m : ℕ) (U B : ℕ → Bool) (hnm : n ≤ m) : ∃ q, enc n U * enc m B =
    pk m (fun k => ((Finset.range n).filter fun j => U j = true ∧ j ≤ k ∧ B (k - j) = true).card) +
      256 ^ m * q := by
  induction n with
  | zero => exact ⟨0, by simp [enc, pk]⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih (by omega)
    have hstep : ∃ q', 256 ^ n * enc m B =
        pk m (fun k => if n ≤ k ∧ B (k - n) = true then 1 else 0) + 256 ^ m * q' := by
      refine ⟨pk n (fun i => (B (m - n + i)).toNat), ?_⟩
      have e1 : enc m B = pk (m - n) (fun i => (B i).toNat) +
          256 ^ (m - n) * pk n (fun i => (B (m - n + i)).toNat) := by
        unfold enc pk
        conv_lhs => rw [show m = m - n + n by omega, Finset.sum_range_add]
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
      have e2 : pk m (fun k => if n ≤ k ∧ B (k - n) = true then 1 else 0) =
          256 ^ n * pk (m - n) (fun i => (B i).toNat) := by
        unfold pk
        conv_lhs => rw [show m = n + (m - n) by omega, Finset.sum_range_add]
        rw [Finset.sum_eq_zero, Nat.zero_add, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun i _ => ?_
          beta_reduce
          rw [pow_add, show n + i - n = i by omega]
          cases B i <;> simp
        · intro i hi
          have := Finset.mem_range.mp hi
          beta_reduce
          rw [if_neg (by omega), Nat.zero_mul]
      rw [e2, e1, Nat.mul_add, ← Nat.mul_assoc, ← pow_add, show n + (m - n) = m by omega]
    obtain ⟨q', hq'⟩ := hstep
    have e : enc (n + 1) U = enc n U + (U n).toNat * 256 ^ n := pk_succ _ _
    cases hU : U n
    · refine ⟨q, ?_⟩
      rw [e, hU]
      simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero]
      rw [hq]; congr 1
      refine pk_congr fun k _ => ?_
      rw [Finset.range_add_one, Finset.filter_insert, if_neg (by simp [hU])]
    · refine ⟨q + q', ?_⟩
      rw [e, hU]
      simp only [Bool.toNat_true, Nat.one_mul]
      rw [Nat.add_mul, hq, hq', Nat.mul_add]
      have := pk_add m (fun k => ((Finset.range n).filter fun j => U j = true ∧ j ≤ k ∧ B (k - j) = true).card)
        (fun k => if n ≤ k ∧ B (k - n) = true then 1 else 0)
      have e3 : pk m (fun k => ((Finset.range (n + 1)).filter
          fun j => U j = true ∧ j ≤ k ∧ B (k - j) = true).card) = pk m (fun k =>
          ((Finset.range n).filter fun j => U j = true ∧ j ≤ k ∧ B (k - j) = true).card +
            (if n ≤ k ∧ B (k - n) = true then 1 else 0)) := by
        refine pk_congr fun k _ => ?_
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hk : n ≤ k ∧ B (k - n) = true
        · rw [if_pos ⟨hU, hk⟩, if_pos hk, Finset.card_insert_of_notMem (by simp)]
        · rw [if_neg (fun h => hk h.2), if_neg hk, Nat.add_zero]
      rw [e3, ← this]; ring

/-- How many elements `j` of `U` satisfy `β ((i + n - j) % n)`. -/
def killCount (n : ℕ) (β : ℕ → Bool) (U : ℕ → Bool) (i : ℕ) : ℕ :=
  ((Finset.range n).filter fun j => U j = true ∧ β ((i + n - j) % n) = true).card

theorem testBit_seven {z : ℕ} (hz : z < 256) : z.testBit 7 = decide (128 ≤ z) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; norm_num; omega

/-! ### Kill counts for more than 127 lanes: the bad set is small, not the number of lanes -/

/-! ## Engine A9 (ported from the merged nine-speed proof in the first Source line): the search mod `p`, there for nine speeds at separation `1/10`

Source: the kernel search `srch`, `loopF`, `pickF` and the lemmas from `fc_eq` to `heavy` are from the proof of
LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H3.R1.H1 (PR 336309, third Source line), changed as
described below; the class order (ratio symmetry) follows proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H2.R1.H4.lean. -/

/-! ### Engine A9: covers of `Z/n` by 9 translates of a fixed set (ten runners)

Kernel code: the search `srch` and its soundness follow the engine of PR 336309 (after the ratio order of proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H2.R1.H4.lean and the
packed counts of engine A of the merged nine-speed proof), changed in three places: covers have exactly `r` more elements, a node whose open set is
empty goes on to all completions, and difference `0` may be allowed (class of repeated residues). `srchW` is one search step whose
loop runs only over a window `[lo, hi)` of its branch set: a class is split into slices by windows. -/

def fc {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ x)

/-- packed set, built by a loop -/
def mkE (n : Nat) (f : Nat → Bool) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (Nat.mul (Bool.toNat (f k)) (Nat.pow 256 k))) n

def bitAt (m k : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m k) 2) 1

/-- two periods of a row -/
def per (h : Nat) (f : Nat → Bool) : Nat := mkE (Nat.mul 2 h) fun k => f (Nat.mod k h)

/-- two periods of the reflected complement -/
def per' (h : Nat) (f : Nat → Bool) : Nat :=
  mkE (Nat.mul 2 h) fun k => Bool.not (f (Nat.mod (Nat.sub h (Nat.mod k h)) h))

/-- the search: `r` elements of `A` are still to be chosen, `U` holds the open times -/
def srch (leaf : List Nat → Bool) (B2 G C R P O O1 s s7 : Nat) (r : Nat) : Nat → Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Bool)
    (fun U _ acc => Nat.rec (motive := fun _ => Bool) (leaf acc) (fun _ _ => true) U)
    (fun r ih U A acc =>
      (fun H => Nat.rec (motive := fun _ => Bool)
        true
        (fun _ _ => (fun (ih : Nat → Nat → List Nat → Bool) (U A H : Nat) (acc : List Nat) =>
            (fun b => (fun c =>
              Nat.rec (motive := fun _ => (Nat → Nat → List Nat → Bool) → List Nat → Nat → Nat → Nat → Bool)
                (fun _ _ _ _ c => Nat.beq c 0)
                (fun _ lp ih acc U A c => Nat.rec (motive := fun _ => Bool) true
                  (fun _ _ => (fun b => Bool.rec (motive := fun _ => Bool) false
                      (lp ih acc U (Nat.sub A b) (Nat.sub c b))
                      (ih (Nat.land U (Nat.shiftRight (Nat.mul G b) s)) (Nat.land A (Nat.shiftRight (Nat.mul C b) s))
                        (List.cons b acc))) (Nat.gcd c P)) c)
                (Nat.mod c 255) ih acc U A c)
              (Bool.rec (motive := fun _ => Nat) (Nat.land A (Nat.shiftRight (Nat.mul B2 b) s)) H (Nat.beq b P)))
            (Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => P)
              (fun _ pk U T m => (fun b => Bool.rec (motive := fun _ => Nat) b (pk U T (Nat.add m 2)) (Nat.beq b P))
                (Nat.gcd (Nat.xor U (Nat.land U (Nat.shiftRight (Nat.add T (Nat.mul (Nat.sub 127 m) O1)) 7))) P))
              (Nat.div (Nat.sub (Nat.mod H 255) 5) 2) U (Nat.shiftRight (Nat.mul A R) s) 1)) ih U A H acc)
        H)
      (Nat.land A (Nat.shiftRight (Nat.add (Nat.mul U B2)
        (Nat.mul (Nat.sub 128 (Nat.div (Nat.add (Nat.mod U 255) r) (Nat.succ r))) O)) s7))) r

/-- the loop over the candidates `c`, with the child as a function -/
def loopF (P : Nat) (child : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, c => Nat.beq c 0
  | f + 1, A, c => if c = 0 then true else
      if child (Nat.gcd c P) A = true then loopF P child f (A - Nat.gcd c P) (c - Nat.gcd c P) else false

/-- an open time with few killers, or `P` -/
def pickF (P O1 U T : Nat) : Nat → Nat → Nat
  | 0, _ => P
  | f + 1, m => if Nat.beq (Nat.gcd (U ^^^ (U &&& ((T + (127 - m) * O1) >>> 7))) P) P = true then pickF P O1 U T f (m + 2)
      else Nat.gcd (U ^^^ (U &&& ((T + (127 - m) * O1) >>> 7))) P

/-- the heavy candidates of a node with `r + 1` elements to choose -/
def hvy (B2 O s7 r U A : Nat) : Nat := A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)

/-- the branch set of that node: the heavy candidates, or the killers of an open time with few killers -/
def bset (B2 R P O O1 s s7 r U A : Nat) : Nat :=
  if Nat.beq (pickF P O1 U ((A * R) >>> s) ((hvy B2 O s7 r U A % 255 - 5) / 2) 1) P = true then hvy B2 O s7 r U A
  else A &&& ((B2 * pickF P O1 U ((A * R) >>> s) ((hvy B2 O s7 r U A % 255 - 5) / 2) 1) >>> s)

/-- the lanes of `X` below `k` -/
def lowL (X k : Nat) : Nat := X &&& (256 ^ k - 1)

/-- one step with `r + 1` elements to choose, its loop restricted to the lanes `[lo, hi)` of the branch set -/
def srchW (leaf : List Nat → Bool) (B2 G C R P O O1 s s7 r lo hi U A : Nat) (acc : List Nat) : Bool :=
  if hvy B2 O s7 r U A = 0 then true else
    loopF P (fun b A => srch leaf B2 G C R P O O1 s s7 r (U &&& ((G * b) >>> s)) (A &&& ((C * b) >>> s)) (b :: acc))
      ((lowL (bset B2 R P O O1 s s7 r U A) hi ^^^ lowL (lowL (bset B2 R P O O1 s s7 r U A) hi) lo) % 255)
      (A ^^^ lowL (bset B2 R P O O1 s s7 r U A) lo)
      (lowL (bset B2 R P O O1 s s7 r U A) hi ^^^ lowL (lowL (bset B2 R P O O1 s s7 r U A) hi) lo)

/-- the logarithms of the chosen powers `256 ^ i`, as literals -/
def leafL (lift : List Nat → Bool) (acc : List Nat) : Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun b _ ih k => Nat.rec (motive := fun _ => Bool) false (fun m _ => ih (fun l => k (List.cons m l)))
      (Nat.div (Nat.add (Nat.mod b 65025) 254) 255)) acc lift

/-- all differences `±d`, `d` in the list, as a bit mask -/
def forb (n : Nat) (ds : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun d _ ih => Nat.lor ih (Nat.lor (Nat.pow 2 d) (Nat.pow 2 (Nat.mod (Nat.sub n d) n)))) ds

/-- slice `[lo, hi)` of the class of covers with `0` and `d` and no difference from `±pre` -/
def clsW (n BM : Nat) (lift : List Nat → Bool) (pre : List Nat) (d lo hi : Nat) : Bool :=
  fc (forb n pre) fun F => fc (Nat.pow 256 n) fun P => fc (mkE n fun _ => true) fun O1 =>
  fc (per n (bitAt BM)) fun B2 => fc (per' n (bitAt BM)) fun G => fc (per n fun k => Bool.not (bitAt F k)) fun C =>
  srchW (leafL lift) B2 G C (Nat.sub (Nat.mul O1 (Nat.succ P)) G) P (Nat.mul O1 P) O1 (Nat.mul 8 n) (Nat.add (Nat.mul 8 n) 7) 7 lo hi
    (Nat.land (Nat.land O1 (Nat.shiftRight (Nat.mul G (Nat.pow 256 0)) (Nat.mul 8 n))) (Nat.shiftRight (Nat.mul G (Nat.pow 256 d)) (Nat.mul 8 n)))
    (Nat.land (Nat.land O1 (Nat.shiftRight (Nat.mul C (Nat.pow 256 0)) (Nat.mul 8 n))) (Nat.shiftRight (Nat.mul C (Nat.pow 256 d)) (Nat.mul 8 n)))
    (List.cons (Nat.pow 256 d) (List.cons (Nat.pow 256 0) List.nil))

/-- the whole classes number `a, ..., a + m - 1` of `ds` -/
def seg (n BM : Nat) (lift : List Nat → Bool) (ds : List Nat) (a m : Nat) : Bool :=
  (List.range m).all fun k => bif Nat.blt (a + k) ds.length then clsW n BM lift (ds.take (a + k)) (ds.getD (a + k) 0) 0 n else true

/-- the slice `[lo, hi)` of class number `a` -/
def slice (n BM : Nat) (lift : List Nat → Bool) (ds : List Nat) (a lo hi : Nat) : Bool :=
  clsW n BM lift (ds.take a) (ds.getD a 0) lo hi


/-! #### Soundness -/

theorem mkE_eq (n : Nat) (f : Nat → Bool) : mkE n f = enc n f := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (· + (f n).toNat * 256 ^ n) ih).trans (pk_succ n _).symm

theorem per_eq (h : ℕ) (f : ℕ → Bool) : per h f = enc (2 * h) fun k => f (k % h) := mkE_eq _ _

theorem per'_eq (h : ℕ) (f : ℕ → Bool) : per' h f = enc (2 * h) fun k => !f ((h - k % h) % h) := mkE_eq _ _

theorem nr0 {α : Type} (a b : α) (x : ℕ) :
    (Nat.rec (motive := fun _ => α) a (fun _ _ => b) x : α) = if x = 0 then a else b := by cases x <;> rfl

theorem br {α : Type} (a b : α) (x : Bool) :
    (Bool.rec (motive := fun _ => α) a b x : α) = if x = true then b else a := by cases x <;> rfl

/-- a shifted copy of the bad set is no larger than the bad set -/
theorem conv_le {n : ℕ} (β U : ℕ → Bool) (k : ℕ) :
    ((Finset.range n).filter fun j => U j = true ∧ j ≤ k ∧ β ((k - j) % n) = true).card ≤
      ((Finset.range n).filter fun j => β j = true).card := by
  refine Finset.card_le_card_of_injOn (fun j => (k - j) % n) ?_ ?_
  · intro j hj
    have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
    have hn : 0 < n := by have := Finset.mem_range.mp hj'.1; omega
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn), hj'.2.2.2⟩)
  · intro a ha b hb hab
    have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    have a1 := Finset.mem_range.mp ha'.1
    have b1 := Finset.mem_range.mp hb'.1
    have a2 := ha'.2.2.1
    have b2 := hb'.2.2.1
    have h : (k - a) % n = (k - b) % n := hab
    have h1 := Nat.div_add_mod (k - a) n
    have h2 := Nat.div_add_mod (k - b) n
    rw [h] at h1
    generalize (k - b) % n = r at h1 h2
    generalize (k - a) / n = q1 at h1
    generalize (k - b) / n = q2 at h2
    rcases Nat.lt_trichotomy q1 q2 with hq | hq | hq
    · have : n * (q1 + 1) ≤ n * q2 := Nat.mul_le_mul_left n hq
      rw [Nat.mul_add] at this; omega
    · subst hq; omega
    · have : n * (q2 + 1) ≤ n * q1 := Nat.mul_le_mul_left n hq
      rw [Nat.mul_add] at this; omega

/-- One multiplication and one addition compare all kill counts with `c`. -/
theorem cand_bit {n : ℕ} (β U : ℕ → Bool) (hβ : ((Finset.range n).filter fun j => β j = true).card ≤ 127)
    (c : ℕ) {i : ℕ} (hi : i < n) :
    ((enc n U * enc (2 * n) (fun k => β (k % n)) +
      (128 - c) * (enc n (fun _ => true) * 256 ^ n)) >>> (8 * n + 7)).testBit (8 * i) =
      decide (c ≤ killCount n β U i) := by
  obtain ⟨q, hq⟩ := enc_mul n (2 * n) U (fun k => β (k % n)) (by omega)
  set t : ℕ → ℕ := fun k => ((Finset.range n).filter
    fun j => U j = true ∧ j ≤ k ∧ β ((k - j) % n) = true).card with ht
  have ht_le : ∀ k, t k ≤ 127 := fun k => (conv_le β U k).trans hβ
  have e1 : (128 - c) * (enc n (fun _ => true) * 256 ^ n) =
      pk (2 * n) (fun k => if n ≤ k then 128 - c else 0) := by
    have h0 : ∑ k ∈ Finset.range n, (if n ≤ k then 128 - c else 0) * 256 ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have := Finset.mem_range.mp hk
      rw [if_neg (by omega), Nat.zero_mul]
    unfold enc pk
    rw [show 2 * n = n + n by omega, Finset.sum_range_add, h0, Nat.zero_add,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    beta_reduce
    rw [if_pos (by omega), pow_add, Bool.toNat_true]; ring
  have e2 : t (i + n) = killCount n β U i := by
    simp only [ht, killCount]
    congr 1
    refine Finset.filter_congr fun j hj => ?_
    have := Finset.mem_range.mp hj
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, by omega, h.2⟩
  rw [hq, e1, Nat.add_right_comm, pk_add, Nat.testBit_shiftRight,
    show 8 * n + 7 + 8 * i = 8 * (i + n) + 7 by omega,
    pk_testBit _ q (by omega) (by omega)]
  · rw [if_pos (by omega)]
    change (t (i + n) + (128 - c)).testBit 7 = _
    have := ht_le (i + n)
    rw [testBit_seven (by omega), e2]
    rw [e2] at this
    congr 1
    apply propext
    omega
  · intro k _
    have := ht_le k
    change t k + (if n ≤ k then 128 - c else 0) < 256
    split <;> omega

/-- `M` lies in the set `V` of indices below `n` -/
def Sub (n : ℕ) (M : List ℕ) (V : ℕ → Bool) : Prop := ∀ y ∈ M, y < n ∧ V y = true

theorem flip_mod {n i j : ℕ} (hi : i < n) (hj : j < n) : (n - (j + n - i) % n) % n = (i + n - j) % n := by
  rcases Nat.lt_or_ge j i with h | h
  · rw [Nat.mod_eq_of_lt (show j + n - i < n by omega), show n - (j + n - i) = i - j by omega,
      show i + n - j = (i - j) + n by omega, Nat.add_mod_right]
  · rw [show j + n - i = (j - i) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show j - i < n by omega),
      show n - (j - i) = i + n - j by omega]

/-- one row of a reflected complement -/
theorem row' {n : ℕ} (β U : ℕ → Bool) {x : ℕ} (hx : x < n) :
    enc n U &&& ((per' n β * 256 ^ x) >>> (8 * n)) = enc n fun j => U j && !β ((x + n - j) % n) := by
  rw [enc_and, per'_eq]
  refine enc_congr fun j hj => ?_
  rw [shift_bit (fun k => !β ((n - k) % n)) hx hj, flip_mod hx hj]

theorem row {n : ℕ} (ν V : ℕ → Bool) {x : ℕ} (hx : x < n) :
    enc n V &&& ((enc (2 * n) (fun k => ν (k % n)) * 256 ^ x) >>> (8 * n)) =
      enc n fun j => V j && ν ((j + n - x) % n) := by
  rw [enc_and]
  exact enc_congr fun j hj => by rw [shift_bit ν hx hj]

theorem loopF_eq (G C P s : ℕ) (ih : ℕ → ℕ → List ℕ → Bool) (acc : List ℕ) (U : ℕ) (f : ℕ) : ∀ A c,
    (Nat.rec (motive := fun _ => (Nat → Nat → List Nat → Bool) → List Nat → Nat → Nat → Nat → Bool)
      (fun _ _ _ _ c => Nat.beq c 0)
      (fun _ lp ih acc U A c => Nat.rec (motive := fun _ => Bool) true
        (fun _ _ => (fun b => Bool.rec (motive := fun _ => Bool) false
            (lp ih acc U (Nat.sub A b) (Nat.sub c b))
            (ih (Nat.land U (Nat.shiftRight (Nat.mul G b) s)) (Nat.land A (Nat.shiftRight (Nat.mul C b) s))
              (List.cons b acc))) (Nat.gcd c P)) c) f ih acc U A c : Bool) =
      loopF P (fun b A => ih (U &&& ((G * b) >>> s)) (A &&& ((C * b) >>> s)) (b :: acc)) f A c := by
  induction f with
  | zero => intro A c; rfl
  | succ f IH =>
    intro A c
    rw [loopF, ← IH, ← br, ← nr0]; rfl

theorem loop_spec {n : ℕ} (child : Nat → Nat → Bool) (M : List ℕ) (fuel : ℕ) :
    ∀ C V : ℕ → Bool, (∀ i < n, C i = true → V i = true) → Sub n M V →
      loopF (256 ^ n) child fuel (enc n V) (enc n C) = true →
      (∃ x ∈ M, ∃ V1, child (256 ^ x) (enc n V1) = true ∧ Sub n M V1) ∨ ∀ y ∈ M, C y = false := by
  induction fuel with
  | zero =>
    intro C V _ hM h
    right
    have h' : Nat.beq (enc n C) 0 = true := h
    rw [Nat.beq_eq, enc_eq_zero] at h'
    exact fun y hy => h' y (hM y hy).1
  | succ f ih =>
    intro C V hCV hM h
    by_cases h0 : enc n C = 0
    · right
      rw [enc_eq_zero] at h0
      exact fun y hy => h0 y (hM y hy).1
    · obtain ⟨b, hb, hCb, _, hg⟩ := enc_low h0
      rw [loopF, if_neg h0, hg] at h
      split at h
      · rename_i hc
        by_cases hbM : b ∈ M
        · exact Or.inl ⟨b, hbM, V, hc, hM⟩
        · rw [enc_sub_single hb hCb, enc_sub_single hb (hCV b hb hCb)] at h
          have hne : ∀ y ∈ M, y ≠ b := fun y hy e => hbM (e ▸ hy)
          rcases ih _ _ (fun i hi hC => by
              simp only [Bool.and_eq_true] at hC ⊢; exact ⟨hCV i hi hC.1, hC.2⟩)
            (fun y hy => ⟨(hM y hy).1, by simp [(hM y hy).2, hne y hy]⟩) h with h3 | h3
          · exact Or.inl h3
          · right
            intro y hy
            have := h3 y hy
            simpa [hne y hy] using this
      · exact absurd h (by decide)

theorem pickF_eq (P O1 U T f : ℕ) : ∀ m,
    (Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => P)
      (fun _ pk U T m => (fun b => Bool.rec (motive := fun _ => Nat) b (pk U T (Nat.add m 2)) (Nat.beq b P))
        (Nat.gcd (Nat.xor U (Nat.land U (Nat.shiftRight (Nat.add T (Nat.mul (Nat.sub 127 m) O1)) 7))) P)) f U T m : ℕ) =
      pickF P O1 U T f m := by
  induction f with
  | zero => intro m; rfl
  | succ f IH =>
    intro m
    rw [pickF, ← IH, ← br]; rfl

theorem pick_spec {n : ℕ} (O1 T : ℕ) (U : ℕ → Bool) (fuel : ℕ) : ∀ m,
    pickF (256 ^ n) O1 (enc n U) T fuel m = 256 ^ n ∨
      ∃ b < n, U b = true ∧ pickF (256 ^ n) O1 (enc n U) T fuel m = 256 ^ b := by
  induction fuel with
  | zero => intro m; exact Or.inl rfl
  | succ f ih =>
    intro m
    rw [pickF]
    split
    · exact ih _
    · rename_i hne
      rw [Nat.beq_eq] at hne
      rw [enc_and, enc_xor] at hne ⊢
      have h0 : enc n (fun i => U i ^^ (U i && ((T + (127 - m) * O1) >>> 7).testBit (8 * i))) ≠ 0 := by
        intro h0; rw [h0, Nat.gcd_zero_left] at hne; exact hne rfl
      obtain ⟨b, hb, hSb, _, hg⟩ := enc_low h0
      refine Or.inr ⟨b, hb, ?_, hg⟩
      cases hU : U b
      · rw [hU] at hSb; exact absurd hSb (by simp)
      · rfl

/-- some member of `M` kills at least the average number of open times -/
theorem heavy {n : ℕ} (β U : ℕ → Bool) (M : List ℕ)
    (hcov : ∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) :
    ((Finset.range n).filter fun j => U j = true).card ≤ (M.map (killCount n β U)).sum := by
  induction M generalizing U with
  | nil =>
    rw [Finset.card_eq_zero.mpr]
    · exact Nat.zero_le _
    · rw [Finset.filter_eq_empty_iff]
      intro j hj hU
      obtain ⟨x, hx, _⟩ := hcov j (Finset.mem_range.mp hj) hU
      exact absurd hx (List.not_mem_nil)
  | cons a M ih =>
    let U' : ℕ → Bool := fun j => U j && !β ((a + n - j) % n)
    have h1 := ih U' (by
      intro j hj hU
      simp only [U', Bool.and_eq_true, Bool.not_eq_true'] at hU
      obtain ⟨x, hx, hb⟩ := hcov j hj hU.1
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hU.2] at hb; exact absurd hb (by decide)
      · exact ⟨x, hx, hb⟩)
    have h2 : (M.map (killCount n β U')).sum ≤ (M.map (killCount n β U)).sum := by
      refine List.sum_le_sum fun x _ => Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, U', Bool.and_eq_true] at hj ⊢
      exact ⟨hj.1, hj.2.1.1, hj.2.2⟩
    have h3 : ((Finset.range n).filter fun j => U j = true).card ≤
        killCount n β U a + ((Finset.range n).filter fun j => U' j = true).card := by
      unfold killCount
      refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_union_le _ _)
      simp only [Finset.mem_union, Finset.mem_filter, U', Bool.and_eq_true, Bool.not_eq_true'] at hj ⊢
      cases hb : β ((a + n - j) % n)
      · exact Or.inr ⟨hj.1, hj.2, rfl⟩
      · exact Or.inl ⟨hj.1, hj.2, rfl⟩
    rw [List.map_cons, List.sum_cons]
    omega

/-- some member of `M` kills at least the average number of open times (lists of exactly `r + 1` elements) -/
theorem heavy_ex' {n : ℕ} (β U : ℕ → Bool) (M : List ℕ) (r : ℕ) (hr : M.length = r + 1)
    (hcov : ∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) :
    ∃ x ∈ M, (((Finset.range n).filter fun j => U j = true).card + r) / (r + 1) ≤ killCount n β U x := by
  by_contra hc
  have hc' : ∀ x ∈ M, killCount n β U x + 1 ≤ (((Finset.range n).filter fun j => U j = true).card + r) / (r + 1) := by
    intro x hx
    by_contra h
    exact hc ⟨x, hx, by omega⟩
  have h1 := heavy β U M hcov
  set c := (((Finset.range n).filter fun j => U j = true).card + r) / (r + 1) with hcdef
  have h2 : ∀ L : List ℕ, (∀ x ∈ L, killCount n β U x + 1 ≤ c) →
      (L.map (killCount n β U)).sum + L.length ≤ L.length * c := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a L ih =>
      intro hL
      have h3 := hL a (List.mem_cons_self ..)
      have h4 := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  have h3 := h2 M hc'
  rw [hr] at h3
  have h4 : (r + 1) * c ≤ ((Finset.range n).filter fun j => U j = true).card + r := Nat.mul_div_le _ _
  omega

/-- the search with named loops -/
theorem srch_succ (leaf : List ℕ → Bool) (B2 G C R P O O1 s s7 r U A : ℕ) (acc : List ℕ) :
    srch leaf B2 G C R P O O1 s s7 (r + 1) U A acc =
      if hvy B2 O s7 r U A = 0 then true else
        loopF P (fun b A => srch leaf B2 G C R P O O1 s s7 r (U &&& ((G * b) >>> s)) (A &&& ((C * b) >>> s)) (b :: acc))
          (bset B2 R P O O1 s s7 r U A % 255) A (bset B2 R P O O1 s s7 r U A) := by
  unfold bset hvy
  rw [← loopF_eq, ← br, ← pickF_eq, ← nr0]
  rfl

theorem lowL_enc {n : ℕ} (S : ℕ → Bool) (k : ℕ) : lowL (enc n S) k = enc n fun i => S i && decide (i < k) := by
  unfold lowL
  rw [enc_and]
  refine enc_congr fun i _ => ?_
  rw [pow256, Nat.testBit_two_pow_sub_one]
  congr 1
  exact decide_eq_decide.mpr (by omega)

/-- the branch set of a node is a subset of its candidates, and a cover meets it -/
theorem bset_spec {n : ℕ} (hn : n < 255) (β : ℕ → Bool) (hβ : ((Finset.range n).filter fun j => β j = true).card ≤ 127)
    (R2 : ℕ) (r : ℕ) (U V : ℕ → Bool) (M : List ℕ) (hlen : M.length = r + 1) (hMV : Sub n M V)
    (hcov : ∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) :
    hvy (enc (2 * n) fun k => β (k % n)) (enc n (fun _ => true) * 256 ^ n) (8 * n + 7) r (enc n U) (enc n V) ≠ 0 ∧
    ∃ Sp : ℕ → Bool, bset (enc (2 * n) fun k => β (k % n)) R2 (256 ^ n) (enc n (fun _ => true) * 256 ^ n)
        (enc n fun _ => true) (8 * n) (8 * n + 7) r (enc n U) (enc n V) = enc n Sp ∧
      (∀ i < n, Sp i = true → V i = true) ∧ ∃ y ∈ M, Sp y = true := by
  set B2 := enc (2 * n) fun k => β (k % n) with hB2
  set O1 := enc n (fun _ => true) with hO1
  have hcard : enc n U % 255 = ((Finset.range n).filter fun j => U j = true).card := enc_card hn U
  set c := (((Finset.range n).filter fun j => U j = true).card + r) / (r + 1) with hc
  set Cs : ℕ → Bool := fun i => V i && decide (c ≤ killCount n β U i) with hCs
  have hcand : hvy B2 (O1 * 256 ^ n) (8 * n + 7) r (enc n U) (enc n V) = enc n Cs := by
    unfold hvy
    rw [hcard, enc_and]
    exact enc_congr fun i hi => by rw [cand_bit β U hβ c hi]
  obtain ⟨x0, hx0, hheavy⟩ := heavy_ex' β U M r hlen hcov
  have hx0C : Cs x0 = true := by
    simp only [hCs, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨(hMV x0 hx0).2, hheavy⟩
  have hne : enc n Cs ≠ 0 := by
    intro h0
    rw [enc_eq_zero] at h0
    rw [h0 x0 (hMV x0 hx0).1] at hx0C; exact absurd hx0C (by decide)
  refine ⟨by rw [hcand]; exact hne, ?_⟩
  unfold bset
  rw [hcand]
  rcases pick_spec O1 ((enc n V * R2) >>> (8 * n)) U ((enc n Cs % 255 - 5) / 2) 1 with h3 | ⟨b, hbn, hUb, h3⟩
  · rw [h3, if_pos (Nat.beq_refl _)]
    exact ⟨Cs, rfl, fun i _ hi => by simp only [hCs, Bool.and_eq_true] at hi; exact hi.1, x0, hx0, hx0C⟩
  · have hbP : (256 : ℕ) ^ b ≠ 256 ^ n := fun e => absurd (Nat.pow_right_injective (by norm_num : 2 ≤ 256) e) (by omega)
    rw [h3, if_neg (by rw [Nat.beq_eq]; exact hbP)]
    refine ⟨fun i => V i && β ((i + n - b) % n), row β V hbn, fun i _ hi => by simp only [Bool.and_eq_true] at hi; exact hi.1, ?_⟩
    obtain ⟨y, hy, hby⟩ := hcov b hbn hUb
    exact ⟨y, hy, by beta_reduce; rw [(hMV y hy).2, hby]; rfl⟩

/-- the search: every cover of exactly `r` more elements reaches the leaf -/
theorem srch_spec {n : ℕ} (hn : n < 255) (β ν : ℕ → Bool) (hβ : ((Finset.range n).filter fun j => β j = true).card ≤ 127)
    (R2 : ℕ) (leaf : List ℕ → Bool) (r : ℕ) :
    ∀ (U V : ℕ → Bool) (A M : List ℕ), (∀ i ∈ A, i < n) →
      srch leaf (enc (2 * n) fun k => β (k % n)) (per' n β) (enc (2 * n) fun k => ν (k % n)) R2 (256 ^ n)
        (enc n (fun _ => true) * 256 ^ n) (enc n fun _ => true) (8 * n) (8 * n + 7) r (enc n U) (enc n V)
        (A.map fun i => 256 ^ i) = true →
      M.length = r → Sub n M V → (∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) →
      (∀ x ∈ M, ∀ y ∈ M.erase x, ν ((y + n - x) % n) = true) →
      ∃ L : List ℕ, L.Perm (A ++ M) ∧ leaf (L.map fun i => 256 ^ i) = true := by
  induction r with
  | zero =>
    intro U V A M hA h hM _ hcov _
    have hM0 : M = [] := List.length_eq_zero_iff.mp hM
    subst hM0
    refine ⟨A, by rw [List.append_nil], ?_⟩
    have hU : enc n U = 0 := by
      rw [enc_eq_zero]
      intro j hj
      by_contra hU
      obtain ⟨x, hx, _⟩ := hcov j hj (by simpa using hU)
      exact absurd hx List.not_mem_nil
    have h' : (Nat.rec (motive := fun _ => Bool) (leaf (A.map fun i => 256 ^ i)) (fun _ _ => true) (enc n U) : Bool) = true := h
    rw [nr0, if_pos hU] at h'
    exact h'
  | succ r ih =>
    intro U V A M hA h hlen hMV hcov hν
    set B2 := enc (2 * n) fun k => β (k % n) with hB2
    set N2 := enc (2 * n) fun k => ν (k % n) with hN2
    set O1 := enc n (fun _ => true) with hO1
    rw [srch_succ] at h
    obtain ⟨hH, Sp, hS, hSV, y0, hy0, hSy0⟩ := bset_spec hn β hβ R2 r U V M hlen hMV hcov
    rw [if_neg hH, hS] at h
    set child : ℕ → ℕ → Bool := fun b W => srch leaf B2 (per' n β) N2 R2 (256 ^ n) (O1 * 256 ^ n) O1 (8 * n) (8 * n + 7) r
      (enc n U &&& ((per' n β * b) >>> (8 * n))) (W &&& ((N2 * b) >>> (8 * n))) (b :: A.map fun i => 256 ^ i) with hchild
    rcases loop_spec child M _ Sp V hSV hMV h with ⟨x, hx, V1, h1, h2⟩ | h4
    · have hxn := (hMV x hx).1
      rw [hchild] at h1
      beta_reduce at h1
      rw [row' β U hxn, hN2, row ν V1 hxn] at h1
      obtain ⟨L, hL, hl'⟩ := ih _ _ (x :: A) (M.erase x)
        (fun i hi => by rcases List.mem_cons.mp hi with rfl | hi; exacts [hxn, hA i hi]) h1
        (by rw [List.length_erase_of_mem hx, hlen]; rfl)
        (fun y hy => by
          have hy' := List.mem_of_mem_erase hy
          refine ⟨(h2 y hy').1, ?_⟩
          rw [(h2 y hy').2, hν x hx y hy]; rfl)
        (fun j hj hU => by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hU
          obtain ⟨y, hy, hb⟩ := hcov j hj hU.1
          refine ⟨y, (List.mem_erase_of_ne ?_).mpr hy, hb⟩
          rintro rfl
          rw [hU.2] at hb; exact absurd hb (by decide))
        (fun a ha b hb => hν a (List.mem_of_mem_erase ha) b (by
          rw [List.erase_comm] at hb; exact List.mem_of_mem_erase hb))
      refine ⟨L, hL.trans ?_, hl'⟩
      rw [List.cons_append]
      exact List.perm_middle.symm.trans (List.Perm.append_left A (List.perm_cons_erase hx).symm)
    · rw [h4 y0 hy0] at hSy0; exact absurd hSy0 (by decide)

/-- one step whose loop runs over the window `[lo, hi)` of the branch set -/
theorem srchW_spec {n : ℕ} (hn : n < 255) (β ν : ℕ → Bool) (hβ : ((Finset.range n).filter fun j => β j = true).card ≤ 127)
    (R2 : ℕ) (leaf : List ℕ → Bool) (r lo hi : ℕ) (U V : ℕ → Bool) (A M : List ℕ) (hA : ∀ i ∈ A, i < n)
    (h : srchW leaf (enc (2 * n) fun k => β (k % n)) (per' n β) (enc (2 * n) fun k => ν (k % n)) R2 (256 ^ n)
        (enc n (fun _ => true) * 256 ^ n) (enc n fun _ => true) (8 * n) (8 * n + 7) r lo hi (enc n U) (enc n V)
        (A.map fun i => 256 ^ i) = true)
    (hlen : M.length = r + 1) (hMV : Sub n M V) (hcov : ∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true)
    (hν : ∀ x ∈ M, ∀ y ∈ M.erase x, ν ((y + n - x) % n) = true)
    (hlo : ∀ y ∈ M, (bset (enc (2 * n) fun k => β (k % n)) R2 (256 ^ n) (enc n (fun _ => true) * 256 ^ n)
        (enc n fun _ => true) (8 * n) (8 * n + 7) r (enc n U) (enc n V)).testBit (8 * y) = true → lo ≤ y)
    (hhi : ∃ y ∈ M, (bset (enc (2 * n) fun k => β (k % n)) R2 (256 ^ n) (enc n (fun _ => true) * 256 ^ n)
        (enc n fun _ => true) (8 * n) (8 * n + 7) r (enc n U) (enc n V)).testBit (8 * y) = true ∧ y < hi) :
    ∃ L : List ℕ, L.Perm (A ++ M) ∧ leaf (L.map fun i => 256 ^ i) = true := by
  set B2 := enc (2 * n) fun k => β (k % n) with hB2
  set N2 := enc (2 * n) fun k => ν (k % n) with hN2
  set O1 := enc n (fun _ => true) with hO1
  obtain ⟨hH, Sp, hS, hSV, _⟩ := bset_spec hn β hβ R2 r U V M hlen hMV hcov
  unfold srchW at h
  rw [if_neg hH, hS, lowL_enc, lowL_enc, lowL_enc, enc_xor, enc_xor] at h
  rw [hS] at hlo hhi
  set W : ℕ → Bool := fun i => (Sp i && decide (i < hi)) ^^ ((Sp i && decide (i < hi)) && decide (i < lo)) with hW
  set V0 : ℕ → Bool := fun i => V i ^^ (Sp i && decide (i < lo)) with hV0
  set child : ℕ → ℕ → Bool := fun b W => srch leaf B2 (per' n β) N2 R2 (256 ^ n) (O1 * 256 ^ n) O1 (8 * n) (8 * n + 7) r
    (enc n U &&& ((per' n β * b) >>> (8 * n))) (W &&& ((N2 * b) >>> (8 * n))) (b :: A.map fun i => 256 ^ i) with hchild
  have hWV : ∀ i < n, W i = true → V0 i = true := by
    intro i hi hw
    simp only [hW, hV0] at hw ⊢
    have hv := hSV i hi
    cases hs : Sp i <;> cases hv' : V i <;> simp_all
  have hMV0 : Sub n M V0 := by
    intro y hy
    refine ⟨(hMV y hy).1, ?_⟩
    simp only [hV0, (hMV y hy).2]
    cases hs : Sp y
    · rfl
    · have := hlo y hy (by rw [enc_bit _ (hMV y hy).1]; exact hs)
      simp [show ¬ y < lo by omega]
  rcases loop_spec child M _ W V0 hWV hMV0 h with ⟨x, hx, V1, h1, h2⟩ | h4
  · have hxn := (hMV x hx).1
    rw [hchild] at h1
    beta_reduce at h1
    rw [row' β U hxn, hN2, row ν V1 hxn] at h1
    obtain ⟨L, hL, hl'⟩ := srch_spec hn β ν hβ R2 leaf r _ _ (x :: A) (M.erase x)
      (fun i hi => by rcases List.mem_cons.mp hi with rfl | hi; exacts [hxn, hA i hi]) h1
      (by rw [List.length_erase_of_mem hx, hlen]; rfl)
      (fun y hy => by
        have hy' := List.mem_of_mem_erase hy
        refine ⟨(h2 y hy').1, ?_⟩
        rw [(h2 y hy').2, hν x hx y hy]; rfl)
      (fun j hj hU => by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hU
        obtain ⟨y, hy, hb⟩ := hcov j hj hU.1
        refine ⟨y, (List.mem_erase_of_ne ?_).mpr hy, hb⟩
        rintro rfl
        rw [hU.2] at hb; exact absurd hb (by decide))
      (fun a ha b hb => hν a (List.mem_of_mem_erase ha) b (by
        rw [List.erase_comm] at hb; exact List.mem_of_mem_erase hb))
    refine ⟨L, hL.trans ?_, hl'⟩
    rw [List.cons_append]
    exact List.perm_middle.symm.trans (List.Perm.append_left A (List.perm_cons_erase hx).symm)
  · obtain ⟨y, hy, hSy, hyhi⟩ := hhi
    have hyn := (hMV y hy).1
    rw [enc_bit _ hyn] at hSy
    have hly := hlo y hy (by rw [enc_bit _ hyn]; exact hSy)
    have := h4 y hy
    simp only [hW, hSy, Bool.true_and, decide_eq_true hyhi, decide_eq_false (show ¬ y < lo by omega),
      Bool.and_false, Bool.xor_false] at this
    exact absurd this (by decide)

theorem bitAt_eq (m k : Nat) : bitAt m k = m.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, bitAt, ← Nat.shiftRight_eq_div_pow]
  change Nat.beq ((m >>> k) % 2) 1 = _
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

theorem forb_bit (n : ℕ) (pre : List ℕ) (m : ℕ) :
    bitAt (forb n pre) m = true ↔ ∃ d ∈ pre, m = d ∨ m = (n - d) % n := by
  rw [bitAt_eq]
  induction pre with
  | nil => simp [forb]
  | cons d ds ih =>
    have e : forb n (d :: ds) = forb n ds ||| (2 ^ d ||| 2 ^ ((n - d) % n)) := rfl
    rw [e, Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, ih, decide_eq_true_eq, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (h | h | h)
      · exact Or.inr h
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inl (Or.inr h.symm)
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
      · exact Or.inl h

/-- the leaf hands the logarithms (all below 255) to `lift` -/
theorem leafL_spec (A : List ℕ) (hA : ∀ i ∈ A, i < 255) :
    ∀ lift : List ℕ → Bool, leafL lift (A.map fun i => 256 ^ i) = true → lift A = true := by
  induction A with
  | nil => exact fun lift h => h
  | cons a A ih =>
    intro lift h
    have key : ∀ a < 255, Nat.div (Nat.add (Nat.mod (256 ^ a) 65025) 254) 255 = a + 1 := by decide +kernel
    have h' : (Nat.rec (motive := fun _ => Bool) false
        (fun m _ => leafL (fun l => lift (m :: l)) (A.map fun i => 256 ^ i))
        (Nat.div (Nat.add (Nat.mod (256 ^ a) 65025) 254) 255) : Bool) = true := h
    rw [key a (hA a (List.mem_cons_self ..))] at h'
    exact ih (fun i hi => hA i (List.mem_cons_of_mem _ hi)) (fun l => lift (a :: l)) h'

/-- what the check of one class gives: every cover with `0`, `d` and no difference from `±pre` passes `lift` -/
def ClsOK (n BM : ℕ) (lift : List ℕ → Bool) (pre : List ℕ) (d : ℕ) : Prop :=
  ∀ M : List ℕ, M.length = 8 → (∀ y ∈ M, y < n) →
    (∀ j < n, ∃ x ∈ 0 :: d :: M, bitAt BM ((x + n - j) % n) = true) →
    (∀ x y R, (0 :: d :: M).Perm (x :: y :: R) → bitAt (forb n pre) ((y + n - x) % n) = false) →
    ∃ L : List ℕ, L.Perm (d :: 0 :: M) ∧ lift L = true

/-- the slices `[lo, w₁), [w₁, w₂), ...` of a class are checked, and the last bound is at least `n` -/
def Wins (n BM : ℕ) (lift : List ℕ → Bool) (pre : List ℕ) (d : ℕ) : ℕ → List ℕ → Prop
  | lo, [] => n ≤ lo
  | lo, hi :: ws => clsW n BM lift pre d lo hi = true ∧ Wins n BM lift pre d hi ws

theorem wins_ok {n BM : ℕ} (hn0 : 0 < n) (hn : n < 255)
    (hβ : ((Finset.range n).filter fun j => bitAt BM j = true).card ≤ 127)
    (lift : List ℕ → Bool) (pre : List ℕ) {d : ℕ} (hd : d < n) (ws : List ℕ) (hw : Wins n BM lift pre d 0 ws) :
    ClsOK n BM lift pre d := by
  intro M hM hMn hcov hperm
  set β : ℕ → Bool := bitAt BM with hβdef
  set ν : ℕ → Bool := fun k => !bitAt (forb n pre) k with hνdef
  set U0 : ℕ → Bool := fun j => ((fun _ => true) j && !β ((0 + n - j) % n)) && !β ((d + n - j) % n) with hU0
  set V0 : ℕ → Bool := fun j => ((fun _ => true) j && ν ((j + n - 0) % n)) && ν ((j + n - d) % n) with hV0
  set R0 := enc n (fun _ => true) * (256 ^ n + 1) - per' n β with hR0
  have e : ∀ lo hi, clsW n BM lift pre d lo hi = srchW (leafL lift) (enc (2 * n) fun k => β (k % n)) (per' n β)
      (enc (2 * n) fun k => ν (k % n)) R0 (256 ^ n) (enc n (fun _ => true) * 256 ^ n) (enc n fun _ => true) (8 * n)
      (8 * n + 7) 7 lo hi (enc n U0) (enc n V0) ([d, 0].map fun i => 256 ^ i) := by
    intro lo hi
    have e1 : clsW n BM lift pre d lo hi = srchW (leafL lift) (per n β) (per' n β) (per n ν)
        (mkE n (fun _ => true) * (256 ^ n + 1) - per' n β) (256 ^ n) (mkE n (fun _ => true) * 256 ^ n)
        (mkE n fun _ => true) (8 * n) (8 * n + 7) 7 lo hi
        ((mkE n (fun _ => true) &&& ((per' n β * 256 ^ 0) >>> (8 * n))) &&& ((per' n β * 256 ^ d) >>> (8 * n)))
        ((mkE n (fun _ => true) &&& ((per n ν * 256 ^ 0) >>> (8 * n))) &&& ((per n ν * 256 ^ d) >>> (8 * n)))
        ([d, 0].map fun i => 256 ^ i) := rfl
    rw [e1, mkE_eq, per_eq, per_eq, row' β _ hn0, row' β _ hd, row ν _ hn0, row ν _ hd]
  have hlen : M.length = 7 + 1 := hM
  have pr0 : ∀ y ∈ M, ν ((y + n - 0) % n) = true ∧ ν ((y + n - d) % n) = true := by
    intro y hy
    have p1 := List.perm_cons_erase hy
    have h1 := hperm 0 y (d :: M.erase y) (((p1.cons d).trans (List.Perm.swap y d _)).cons 0)
    have h2 := hperm d y (0 :: M.erase y) ((List.Perm.swap d 0 M).trans (((p1.cons 0).trans (List.Perm.swap y 0 _)).cons d))
    exact ⟨by simp only [hνdef, h1]; rfl, by simp only [hνdef, h2]; rfl⟩
  have hMV : Sub n M V0 := by
    intro y hy
    refine ⟨hMn y hy, ?_⟩
    simp only [hV0, (pr0 y hy).1, (pr0 y hy).2, Bool.and_self]
  have hcov' : ∀ j < n, U0 j = true → ∃ x ∈ M, β ((x + n - j) % n) = true := by
    intro j hj hU
    simp only [hU0, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hU
    obtain ⟨x, hx, hb⟩ := hcov j hj
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hU.1] at hb; exact absurd hb (by decide)
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [hU.2] at hb; exact absurd hb (by decide)
      · exact ⟨x, hx, hb⟩
  have hν' : ∀ x ∈ M, ∀ y ∈ M.erase x, ν ((y + n - x) % n) = true := by
    intro x hx y hy
    have p1 := (List.perm_cons_erase hx).trans ((List.perm_cons_erase hy).cons x)
    have h1 := hperm x y (0 :: d :: (M.erase x).erase y) (((p1.cons d).cons 0).trans
      ((((List.Perm.swap x d _).trans ((List.Perm.swap y d _).cons x)).cons 0).trans
        ((List.Perm.swap x 0 _).trans ((List.Perm.swap y 0 _).cons x))))
    simp only [hνdef, h1]; rfl
  have hA : ∀ i ∈ [d, 0], i < n := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> assumption
  obtain ⟨_, Sp, hS, _, y0, hy0, hSy0⟩ := bset_spec hn β hβ R0 7 U0 V0 M hlen hMV hcov'
  have key : ∀ (ws : List ℕ) (lo : ℕ), Wins n BM lift pre d lo ws →
      (∀ y ∈ M, (bset (enc (2 * n) fun k => β (k % n)) R0 (256 ^ n) (enc n (fun _ => true) * 256 ^ n)
        (enc n fun _ => true) (8 * n) (8 * n + 7) 7 (enc n U0) (enc n V0)).testBit (8 * y) = true → lo ≤ y) →
      ∃ L : List ℕ, L.Perm ([d, 0] ++ M) ∧ leafL lift (L.map fun i => 256 ^ i) = true := by
    intro ws
    induction ws with
    | nil =>
      intro lo hw hlo
      have hw' : n ≤ lo := hw
      have := hlo y0 hy0 (by rw [hS, enc_bit _ (hMn y0 hy0)]; exact hSy0)
      have := hMn y0 hy0
      omega
    | cons hi ws ih =>
      intro lo hw hlo
      obtain ⟨hc, hw⟩ := hw
      by_cases hh : ∃ y ∈ M, (bset (enc (2 * n) fun k => β (k % n)) R0 (256 ^ n) (enc n (fun _ => true) * 256 ^ n)
          (enc n fun _ => true) (8 * n) (8 * n + 7) 7 (enc n U0) (enc n V0)).testBit (8 * y) = true ∧ y < hi
      · rw [e] at hc
        exact srchW_spec hn β ν hβ R0 (leafL lift) 7 lo hi U0 V0 [d, 0] M hA hc hlen hMV hcov' hν' hlo hh
      · exact ih hi hw (fun y hy hs => by
          by_contra hlt
          exact hh ⟨y, hy, hs, by omega⟩)
  obtain ⟨L, hL, hl⟩ := key ws 0 hw (fun _ _ _ => Nat.zero_le _)
  have hLn : ∀ i ∈ L, i < 255 := by
    intro i hi
    have := hL.mem_iff.mp hi
    simp only [List.cons_append, List.nil_append, List.mem_cons] at this
    rcases this with rfl | rfl | h
    · omega
    · omega
    · have := hMn i h; omega
  exact ⟨L, hL, leafL_spec L hLn lift hl⟩

/-- the bad set has at most 127 elements -/
def cardOK (n BM : ℕ) : Bool := Nat.ble (mkE n (bitAt BM) % 255) 127

theorem cardOK_spec {n BM : ℕ} (hn : n < 255) (h : cardOK n BM = true) :
    ((Finset.range n).filter fun j => bitAt BM j = true).card ≤ 127 := by
  unfold cardOK at h
  rw [mkE_eq, enc_card hn] at h
  exact Nat.le_of_ble_eq_true h

/-- `ds` names every difference up to sign -/
def dsOK (n : ℕ) (ds : List ℕ) : Bool :=
  (ds.all fun d => Nat.blt d n) &&
    (List.range n).all fun j => ds.any fun d => Nat.beq j d || Nat.beq j (Nat.mod (Nat.sub n d) n)

/-- `BM` contains every logarithm that is bad at time `1` (separation `1/11`) -/
def bmOK (p g BM : ℕ) : Bool :=
  (List.range (p / 2)).all fun k => bitAt BM k ||
    (Nat.ble p (11 * (g ^ k % p)) && Nat.ble (11 * (g ^ k % p)) (10 * p))

/-- All classes from number `a` on are checked: `(m, [])` = the next `m` whole classes in one check, `(_, ws)` = the next
class in the slices with upper bounds `ws`. -/
def Blocks (n BM : ℕ) (lift : List ℕ → Bool) (ds : List ℕ) : ℕ → List (ℕ × List ℕ) → Prop
  | a, [] => ds.length ≤ a
  | a, (m, []) :: ms => seg n BM lift ds a m = true ∧ Blocks n BM lift ds (a + m) ms
  | a, (_, w :: ws) :: ms => Wins n BM lift (ds.take a) (ds.getD a 0) 0 (w :: ws) ∧ Blocks n BM lift ds (a + 1) ms

theorem Blocks.get {n BM : ℕ} {lift : List ℕ → Bool} {ds : List ℕ} (hn0 : 0 < n) (hn : n < 255)
    (hβ : ((Finset.range n).filter fun j => bitAt BM j = true).card ≤ 127) (hds : ∀ d ∈ ds, d < n) :
    ∀ (ms : List (ℕ × List ℕ)) (a : ℕ), Blocks n BM lift ds a ms →
    ∀ k, a ≤ k → ∀ hk : k < ds.length, ClsOK n BM lift (ds.take k) ds[k]
  | [], a, h, k, hak, hk => by have h' : ds.length ≤ a := h; omega
  | (m, []) :: ms, a, h, k, hak, hk => by
    rcases Nat.lt_or_ge k (a + m) with h1 | h1
    · have h2 := List.all_eq_true.mp h.1 (k - a) (List.mem_range.mpr (by omega))
      rw [show a + (k - a) = k by omega, show Nat.blt k ds.length = true from Nat.ble_eq.mpr hk] at h2
      have h3 : clsW n BM lift (ds.take k) (ds.getD k 0) 0 n = true := h2
      rw [List.getD_eq_getElem _ _ hk] at h3
      exact wins_ok hn0 hn hβ lift _ (hds _ (List.getElem_mem hk)) [n] ⟨h3, le_rfl⟩
    · exact Blocks.get hn0 hn hβ hds ms (a + m) h.2 k h1 hk
  | (_, w :: ws) :: ms, a, h, k, hak, hk => by
    rcases Nat.eq_or_lt_of_le hak with rfl | h1
    · have h3 := h.1
      rw [List.getD_eq_getElem _ _ hk] at h3
      exact wins_ok hn0 hn hβ lift _ (hds _ (List.getElem_mem hk)) _ h3
    · exact Blocks.get hn0 hn hβ hds ms (a + 1) h.2 k h1 hk

theorem shift_shift (n i a b : ℕ) : ((i + a) % n + b) % n = (i + (a + b)) % n := by rw [Nat.mod_add_mod, Nat.add_assoc]

/-- What the search proves for a prime `p` and a primitive root `g`: logarithms `i < p / 2` stand for the residues `±g ^ i`. -/
def Spec10 (p g : ℕ) (lift : List ℕ → Bool) : Prop :=
  ∀ P : List ℕ → Prop,
    (∀ l l' : List ℕ, l.Perm l' → P l → P l') →
    (∀ c l, P (l.map fun i => (i + c) % (p / 2)) → P l) →
    (∀ t l, t < p / 2 → (∀ i ∈ l, p ≤ 11 * (g ^ ((i + t) % (p / 2)) % p) ∧ 11 * (g ^ ((i + t) % (p / 2)) % p) ≤ 10 * p) → P l) →
    (∀ l, l.length = 10 → (∀ i ∈ l, i < p / 2) → lift l = true → P l) →
    ∀ l : List ℕ, l.length = 10 → (∀ i ∈ l, i < p / 2) → P l

theorem search_spec10 {p g BM : ℕ} {lift : List ℕ → Bool} {ds : List ℕ} (ms : List (ℕ × List ℕ)) (hn0 : 0 < p / 2)
    (hn : p / 2 < 255) (hb : bmOK p g BM = true) (hcard : cardOK (p / 2) BM = true) (hds : dsOK (p / 2) ds = true)
    (hc : Blocks (p / 2) BM lift ds 0 ms) : Spec10 p g lift := by
  intro P hperm hshift htime hlift l hlen hl
  set n := p / 2 with hndef
  have hβ := cardOK_spec hn hcard
  by_cases hgood : ∃ t < n, ∀ i ∈ l, p ≤ 11 * (g ^ ((i + t) % n) % p) ∧ 11 * (g ^ ((i + t) % n) % p) ≤ 10 * p
  · obtain ⟨t, ht, h⟩ := hgood
    exact htime t l ht h
  have hbad : ∀ t < n, ∃ i ∈ l, bitAt BM ((i + t) % n) = true := by
    intro t ht
    by_contra hcon
    refine hgood ⟨t, ht, fun i hi => ?_⟩
    have h1 := List.all_eq_true.mp hb ((i + t) % n) (List.mem_range.mpr (Nat.mod_lt _ hn0))
    rw [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h1
    rcases h1 with h1 | h1
    · exact absurd ⟨i, hi, h1⟩ hcon
    · exact h1
  simp only [dsOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true, Nat.beq_eq] at hds
  obtain ⟨hdn, hdall⟩ := hds
  have hdn' : ∀ d ∈ ds, d < n := fun d hd => Nat.ble_eq.mp (hdn d hd)
  -- a translate of `l` contains `0` and the `k`-th difference
  let Q : ℕ → Prop := fun k => ∃ hk : k < ds.length, ∃ c M, (l.map fun i => (i + c) % n).Perm (0 :: ds[k] :: M)
  have pair : ∀ c x y M, (l.map fun i => (i + c) % n).Perm (x :: y :: M) → ∀ k, ∀ hk : k < ds.length,
      (y + n - x) % n = ds[k] ∨ (y + n - x) % n = (n - ds[k]) % n → Q k := by
    intro c x y M h k hk hor
    have hmem : ∀ z ∈ x :: y :: M, z < n := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp (h.mem_iff.mpr hz)
      exact Nat.mod_lt _ hn0
    have hx := hmem x (by simp)
    have hy := hmem y (by simp)
    have hdk := hdn' _ (List.getElem_mem hk)
    have main : ∀ x y, x < n → y < n → (l.map fun i => (i + c) % n).Perm (x :: y :: M) → (y + n - x) % n = ds[k] → Q k := by
      intro x y hx hy h he
      refine ⟨hk, c + (n - x), M.map fun i => (i + (n - x)) % n, ?_⟩
      have h1 := h.map fun i => (i + (n - x)) % n
      rw [List.map_map] at h1
      have e : ((fun i => (i + (n - x)) % n) ∘ fun i => (i + c) % n) = fun i => (i + (c + (n - x))) % n := by
        funext i; exact shift_shift n i c (n - x)
      rw [e, List.map_cons, List.map_cons, show x + (n - x) = n by omega, Nat.mod_self,
        show y + (n - x) = y + n - x by omega, he] at h1
      exact h1
    rcases hor with he | he
    · exact main x y hx hy h he
    · refine main y x hy hx (h.trans (List.Perm.swap y x M)) ?_
      have := flip_mod (n := n) hy hx
      have h2 := flip_mod (n := n) hx hy
      rw [← h2, he]
      rcases Nat.eq_zero_or_pos ds[k] with h0 | h0
      · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (show n - ds[k] < n by omega), show n - (n - ds[k]) = ds[k] by omega, Nat.mod_eq_of_lt hdk]
  have hex : ∃ k, Q k := by
    obtain ⟨x, y, M, hlM⟩ : ∃ x y M, l = x :: y :: M := by
      match l, hlen with
      | x :: y :: M, _ => exact ⟨x, y, M, rfl⟩
    have e : (l.map fun i => (i + 0) % n) = l := by
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun i hi => by rw [Nat.add_zero, Nat.mod_eq_of_lt (hl i hi)]; rfl
    obtain ⟨d, hd, hor⟩ := hdall ((y + n - x) % n) (Nat.mod_lt _ hn0)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    exact ⟨k, pair 0 x y M (by rw [e, hlM]) k hk hor⟩
  classical
  obtain ⟨hk, c, M, hM⟩ := Nat.find_spec hex
  have hmin := fun k' (h : k' < Nat.find hex) => Nat.find_min hex h
  set k := Nat.find hex with hkdef
  have hMn : ∀ z ∈ 0 :: ds[k] :: M, z < n := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hM.mem_iff.mpr hz)
    exact Nat.mod_lt _ hn0
  obtain ⟨L, hL, hlL⟩ := Blocks.get hn0 hn hβ hdn' ms 0 hc k (Nat.zero_le _) hk M
    (by have := hM.length_eq; rw [List.length_map, hlen] at this; simp only [List.length_cons] at this; omega)
    (fun y hy => hMn y (by simp [hy]))
    (by
      intro j hj
      obtain ⟨i, hi, hb⟩ := hbad ((c + (n - j)) % n) (Nat.mod_lt _ hn0)
      refine ⟨(i + c) % n, hM.mem_iff.mp (List.mem_map.mpr ⟨i, hi, rfl⟩), ?_⟩
      rw [show (i + c) % n + n - j = (i + c) % n + (n - j) by omega, shift_shift]
      rwa [Nat.add_mod_mod] at hb)
    (by
      intro x y R hR
      by_contra hcon
      rw [Bool.not_eq_false, forb_bit] at hcon
      obtain ⟨d, hd, hor⟩ := hcon
      obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hd
      rw [List.length_take] at hk'
      rw [List.getElem_take] at hor
      exact hmin k' (by omega) (pair c x y R (hM.trans hR) k' (by omega) hor))
  apply hshift c
  refine hperm L _ (hL.trans ((List.Perm.swap 0 ds[k] M).trans hM.symm)) (hlift L ?_ ?_ hlL)
  · have := hM.length_eq
    rw [List.length_map, hlen] at this
    rw [hL.length_eq]; simpa using this.symm
  · intro i hi
    refine hMn i ?_
    have := hL.mem_iff.mp hi
    simp only [List.mem_cons] at this ⊢
    tauto

/-- the search's result in the shape of the eleven-runner glue -/
theorem logSearch_of_spec10 {p g : ℕ} {lift : List ℕ → Bool} (h : Spec10 p g lift) : LogSearchSpec p g lift := by
  intro P hperm hshift htime hlift l hlen hl
  refine h P hperm hshift (fun t l ht hgood => htime t l ht fun i hi hbad => hbad ?_) hlift l hlen hl
  unfold good
  rw [Nat.one_mul, Nat.mod_mod]
  exact hgood i hi


/-! ### Engine L11: the lift mod `22 p` (kernel code)

A list of ten logarithms `l` (speeds `g ^ l` mod `p`) that the search mod `p` could not settle is lifted for all
parity vectors at once.
* Times are laid out in log coordinates: lane `j` (width `p - 1`) of a row holds the times `s` with `s = g ^ k` mod `p`
  and `s = ds[j]` mod 22; one more bit per time digit stands for the times divisible by `p`. A row is a sum of shifted
  base words.
* Level 2: times divisible by 11 only see the parities of the speeds. One packed number has a lane for each of the 1024
  parity vectors (`blk2`); the empty lanes that the counts allow are listed and handled elsewhere (`hardLL`). -/

namespace L11

/-- bits `f 0 .. f (n-1)` -/
def bitsR (f : Nat → Bool) (n : Nat) : Nat :=
  Nat.rec 0 (fun k acc => Nat.add acc (bif f k then Nat.pow 2 k else 0)) n

/-- `n` lanes of width `W`, each holding 1 -/
def rep (W n : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.pow 2 (Nat.mul W n)) 1) (Nat.sub (Nat.pow 2 W) 1)

def bitAt (m k : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m k) 2) 1

/-- the number below `22 p` that is `r` mod `p` and `m` mod 22 (`p ^ 9` is the inverse of `p` mod 22) -/
def yv (p r m : Nat) : Nat :=
  Nat.add r (Nat.mul p (Nat.mod (Nat.mul (Nat.add m (Nat.mul 21 r)) (Nat.pow p 9)) 22))

/-- it lies in `[2 p, 20 p]` -/
def gv (p r m : Nat) : Bool := (fun v => Nat.ble (Nat.mul 2 p) v && Nat.ble v (Nat.mul 20 p)) (yv p r m)

/-- base word: bit `k < 2 (p - 1)` says whether `g ^ k` mod `p`, `m` mod 22 is in the window -/
def base (p g m : Nat) : Nat :=
  bitsR (fun k => gv p (Nat.mod (Nat.pow g k) p) m) (Nat.mul 2 (Nat.sub p 1))

/-- evaluate a small number to a literal first (memoised calls then hit the cache) -/
def fz (x : Nat) (f : Nat → Nat) : Nat := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

/-- the `p - 1` bits of the base word from `l` on -/
def seg (p g l m : Nat) : Nat :=
  fz m (fun m => fz l (fun l => Nat.mod (Nat.shiftRight (base p g m) l) (Nat.pow 2 (Nat.sub p 1))))

/-- lanes `j` of width `p - 1`: good times `g ^ k` mod `p`, `ds[j]` mod 22, for a speed `g ^ l` mod `p`, `c` mod 22 -/
def rowL (p g l c : Nat) (ds : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun d _ ih => Nat.add (seg p g l (Nat.mod (Nat.mul d c) 22)) (Nat.mul ih (Nat.pow 2 (Nat.sub p 1)))) ds

/-- one bit per time digit `ds[j]` for the time divisible by `p` -/
def rowX (p c : Nat) (ds : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun d _ ih => Nat.add (bif gv p 0 (Nat.mod (Nat.mul d c) 22) then 1 else 0) (Nat.mul ih 2)) ds

def row (p g l c : Nat) (ds : List Nat) : Nat :=
  Nat.add (rowL p g l c ds) (Nat.mul (rowX p c ds) (Nat.pow 2 (Nat.mul (List.length ds) (Nat.sub p 1))))

/-! #### Level 2: lanes for the 1024 parity vectors -/

/-- lane width: `2 (p - 1) + 2` times and a guard bit -/
def lw (p : Nat) : Nat := Nat.add (Nat.mul 2 p) 1

/-- lanes `v < N` of width `W`: lane `v` holds `r0` or `r1` by the binary digit of `v` with weight `q` -/
def blk2 (W N q m r0 r1 : Nat) : Nat :=
  Nat.mod (Nat.mul (Nat.add (Nat.mul r0 (rep W q)) (Nat.mul (Nat.mul r1 (rep W q)) (Nat.pow 2 (Nat.mul W q))))
    (rep (Nat.mul (Nat.mul W q) 2) m)) (Nat.pow 2 (Nat.mul W N))

/-- AND of the blocks of the speeds at positions `i, i + 1, ...` (times `0` and `11` mod 22) -/
def lanes (p g : Nat) (ls : List Nat) (i : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.sub (Nat.pow 2 (Nat.mul (lw p) 1024)) 1)
    (fun l _ ih i => Nat.land
      (blk2 (lw p) 1024 (Nat.pow 2 i) (Nat.pow 2 (Nat.sub 9 i)) (row p g l 0 [0, 11]) (row p g l 1 [0, 11]))
      (ih (Nat.succ i))) ls i

/-- the lane starts of the nonempty lanes -/
def guard (p X : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.add X (Nat.mul (rep (lw p) 1024) (Nat.sub (Nat.pow 2 (Nat.mul 2 p)) 1)))
    (Nat.mul 2 p)) (rep (lw p) 1024)

/-- number of odd speeds in the parity vector `v` -/
def popc (v : Nat) : Nat := Nat.rec 0 (fun k acc => Nat.add acc (Nat.mod (Nat.shiftRight v k) 2)) 10

/-- the counts allow `v`: between 1 and 8 even speeds -/
def okPop (v : Nat) : Bool := Nat.ble 2 (popc v) && Nat.ble (popc v) 9

/-- the lane starts of the allowed parity vectors -/
def alwN (p n : Nat) : Nat :=
  Nat.rec 0 (fun v acc => Nat.add acc (bif okPop v then Nat.pow 2 (Nat.mul (lw p) v) else 0)) n

def alw (p : Nat) : Nat := alwN p 1024

/-! #### The lift used inside the search: lanes only, hard leaves looked up -/

/-- insert into an ascending list -/
def ins (x : Nat) (l : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [x]
    (fun y ys ih => bif Nat.ble x y then List.cons x (List.cons y ys) else List.cons y ih) l

def isort (l : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) [] (fun x _ ih => ins x ih) l

/-- level 2 alone settles the list -/
def fastOK (p g : Nat) (ls : List Nat) : Bool :=
  Nat.beq (Nat.xor (alw p) (Nat.land (alw p) (guard p (lanes p g ls 0)))) 0

/-- `HL`: the sorted hard lists, each proved separately -/
def liftH (p g : Nat) (HL : List (List Nat)) (ls : List Nat) : Bool := fastOK p g ls || List.elem (isort ls) HL

/-! #### Hard lists: the open parity vectors -/

/-- lane starts of the allowed parity vectors whose lane is empty -/
def zmask (p g : Nat) (ls : List Nat) : Nat := Nat.xor (alw p) (Nat.land (alw p) (guard p (lanes p g ls 0)))

/-- lane starts of the parity vectors `Vs` -/
def vmask (p : Nat) (Vs : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun v _ ih => Nat.lor (Nat.pow 2 (Nat.mul (lw p) v)) ih) Vs

/-- every empty allowed lane is in `Vs` -/
def zcov (p g : Nat) (ls Vs : List Nat) : Bool :=
  (fun Z => Nat.beq (Nat.xor Z (Nat.land Z (vmask p Vs))) 0) (zmask p g ls)

/-! #### Soundness: arithmetic of the time layout -/

theorem fz_eq (x : ℕ) (f : ℕ → ℕ) : fz x f = f x := by cases x <;> rfl

theorem bitAt_eq (m k : ℕ) : bitAt m k = m.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, bitAt, ← Nat.shiftRight_eq_div_pow]
  change Nat.beq ((m >>> k) % 2) 1 = _
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

theorem bitsR_succ (f : ℕ → Bool) (n : ℕ) :
    bitsR f (n + 1) = bitsR f n + (bif f n then 2 ^ n else 0) := rfl

theorem bitsR_lt (f : ℕ → Bool) (n : ℕ) : bitsR f n < 2 ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [bitsR_succ, pow_succ]
    cases f n <;> simp <;> omega

theorem bitsR_testBit (f : ℕ → Bool) {n k : ℕ} (hk : k < n) : (bitsR f n).testBit k = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e : bitsR f (n + 1) = 2 ^ n * (f n).toNat + bitsR f n := by
      rw [bitsR_succ]; cases f n <;> simp [Nat.add_comm]
    rw [e, Nat.testBit_two_pow_mul_add _ (bitsR_lt f n)]
    rcases Nat.lt_or_ge k n with h | h
    · rw [if_pos h, ih h]
    · obtain rfl : k = n := by omega
      rw [if_neg (by omega), Nat.sub_self]
      cases f k <;> rfl

/-- bits of `a + 2 ^ n * b` with `a < 2 ^ n` -/
theorem testBit_low_high {a b n : ℕ} (ha : a < 2 ^ n) (k : ℕ) :
    (a + b * 2 ^ n).testBit k = if k < n then a.testBit k else b.testBit (k - n) := by
  rw [show a + b * 2 ^ n = 2 ^ n * b + a by ring, Nat.testBit_two_pow_mul_add _ ha]

theorem low_high_lt {a b n m : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ m) : a + b * 2 ^ n < 2 ^ (m + n) := by
  rw [pow_add]
  have : b * 2 ^ n + 2 ^ n ≤ 2 ^ m * 2 ^ n := by
    have := Nat.mul_le_mul_right (2 ^ n) (Nat.succ_le_of_lt hb)
    rw [Nat.succ_mul] at this; exact this
  omega

/-! numbers mod `22 p` -/

theorem coprime22 {p : ℕ} (hp : p.Prime) (h11 : 11 < p) : Nat.Coprime p 22 := by
  have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have h11' : Nat.Coprime p 11 := (Nat.coprime_primes hp (by norm_num)).mpr (by omega)
  simpa using Nat.Coprime.mul_right h2 h11'

theorem p10_mod22 {p : ℕ} (hp : Nat.Coprime p 22) : p ^ 10 % 22 = 1 := by
  have h2 : p % 2 = 1 := by
    have := Nat.Coprime.coprime_dvd_right (show 2 ∣ 22 by norm_num) hp
    rw [Nat.coprime_two_right] at this
    exact Nat.odd_iff.mp this
  have h11 : p % 11 ≠ 0 := by
    intro h
    have := Nat.Coprime.coprime_dvd_right (show 11 ∣ 22 by norm_num) hp
    have h' : 11 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm this) h'
    omega
  rw [Nat.pow_mod]
  have : p % 22 = 1 ∨ p % 22 = 3 ∨ p % 22 = 5 ∨ p % 22 = 7 ∨ p % 22 = 9 ∨ p % 22 = 13 ∨ p % 22 = 15 ∨
      p % 22 = 17 ∨ p % 22 = 19 ∨ p % 22 = 21 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h <;> rw [h]

theorem yv_lt {p r m : ℕ} (hr : r < p) : yv p r m < 22 * p := by
  change r + p * ((m + 21 * r) * p ^ 9 % 22) < 22 * p
  have h1 : (m + 21 * r) * p ^ 9 % 22 < 22 := Nat.mod_lt _ (by norm_num)
  have h2 : p * ((m + 21 * r) * p ^ 9 % 22) ≤ p * 21 := Nat.mul_le_mul_left p (by omega)
  omega

theorem yv_modp {p r m : ℕ} (hr : r < p) : yv p r m % p = r := by
  change (r + p * ((m + 21 * r) * p ^ 9 % 22)) % p = r
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem yv_mod22 {p r m : ℕ} (hp : Nat.Coprime p 22) (hm : m < 22) : yv p r m % 22 = m := by
  change (r + p * ((m + 21 * r) * p ^ 9 % 22)) % 22 = m
  have h1 : p * ((m + 21 * r) * p ^ 9 % 22) % 22 = (m + 21 * r) % 22 := by
    rw [Nat.mul_mod_mod, show p * ((m + 21 * r) * p ^ 9) = (m + 21 * r) * p ^ 10 by ring, Nat.mul_mod,
      p10_mod22 hp, Nat.mul_one, Nat.mod_mod]
  omega

/-- A number below `22 p` is determined by its residues mod `p` and mod 22. -/
theorem crt_eq {p x r m : ℕ} (hp : Nat.Coprime p 22) (hx : x < 22 * p) (hr : r < p) (hm : m < 22)
    (h1 : x % p = r) (h2 : x % 22 = m) : x = yv p r m := by
  have hz := yv_lt (m := m) hr
  have e : x ≡ yv p r m [MOD p * 22] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hp).mp ⟨by
      change x % p = yv p r m % p; rw [h1, yv_modp hr], by
      change x % 22 = yv p r m % 22; rw [h2, yv_mod22 hp hm]⟩
  have e' : x % (p * 22) = yv p r m % (p * 22) := e
  rwa [Nat.mod_eq_of_lt (by linarith), Nat.mod_eq_of_lt (by linarith)] at e'

theorem gv_spec {p r m : ℕ} (h : gv p r m = true) : 2 * p ≤ yv p r m ∧ yv p r m ≤ 20 * p := by
  unfold gv at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact h

/-- the product of a time and a speed mod `22 p` -/
theorem win_of_gv {p s y r m : ℕ} (hp : Nat.Coprime p 22) (hp0 : 0 < p) (hr : r < p) (hm : m < 22)
    (h1 : s * y % p = r) (h2 : s * y % 22 = m) (hg : gv p r m = true) :
    2 * p ≤ s * y % (22 * p) ∧ s * y % (22 * p) ≤ 20 * p := by
  have hx : s * y % (22 * p) < 22 * p := Nat.mod_lt _ (by omega)
  have e := crt_eq hp hx hr hm (by rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 22 rfl), h1])
    (by rw [Nat.mod_mod_of_dvd _ (Dvd.intro p rfl), h2])
  rw [e]
  exact gv_spec hg

/-! rows -/

theorem base_testBit {p g m k : ℕ} (hk : k < 2 * (p - 1)) :
    (base p g m).testBit k = gv p (g ^ k % p) m := by
  unfold base
  exact bitsR_testBit (fun k => gv p (Nat.mod (Nat.pow g k) p) m) hk

theorem seg_lt (p g l m : ℕ) : seg p g l m < 2 ^ (p - 1) := by
  unfold seg; rw [fz_eq, fz_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem seg_testBit {p g l m k : ℕ} (hk : k < p - 1) :
    (seg p g l m).testBit k = (base p g m).testBit (l + k) := by
  unfold seg; rw [fz_eq, fz_eq]
  change ((base p g m >>> l) % 2 ^ (p - 1)).testBit k = _
  rw [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and, Nat.testBit_shiftRight]

theorem rowL_cons (p g l c d : ℕ) (ds : List ℕ) :
    rowL p g l c (d :: ds) = seg p g l (d * c % 22) + rowL p g l c ds * 2 ^ (p - 1) := rfl

theorem rowL_lt (p g l c : ℕ) : ∀ ds : List ℕ, rowL p g l c ds < 2 ^ (ds.length * (p - 1))
  | [] => by change 0 < _; exact Nat.two_pow_pos _
  | d :: ds => by
    rw [rowL_cons, List.length_cons, Nat.succ_mul]
    exact low_high_lt (seg_lt _ _ _ _) (rowL_lt p g l c ds)

theorem rowL_testBit (p g l c : ℕ) (hp1 : 0 < p - 1) : ∀ (ds : List ℕ) (τ : ℕ), τ < ds.length * (p - 1) →
    (rowL p g l c ds).testBit τ = (seg p g l (ds.getD (τ / (p - 1)) 0 * c % 22)).testBit (τ % (p - 1))
  | [], τ, h => by simp at h
  | d :: ds, τ, h => by
    rw [rowL_cons, testBit_low_high (seg_lt _ _ _ _)]
    rcases Nat.lt_or_ge τ (p - 1) with h1 | h1
    · rw [if_pos h1, Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1]; rfl
    · rw [if_neg (by omega)]
      rw [List.length_cons, Nat.succ_mul] at h
      rw [rowL_testBit p g l c hp1 ds (τ - (p - 1)) (by omega)]
      obtain ⟨x, rfl⟩ : ∃ x, τ = x + (p - 1) := ⟨τ - (p - 1), by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_div_right x hp1, Nat.add_mod_right]
      rfl

theorem rowX_cons (p c d : ℕ) (ds : List ℕ) :
    rowX p c (d :: ds) = (bif gv p 0 (d * c % 22) then 1 else 0) + rowX p c ds * 2 ^ 1 := by
  change _ + rowX p c ds * 2 = _; rfl

theorem rowX_lt (p c : ℕ) : ∀ ds : List ℕ, rowX p c ds < 2 ^ ds.length
  | [] => by change 0 < _; exact Nat.two_pow_pos _
  | d :: ds => by
    rw [rowX_cons, List.length_cons]
    exact low_high_lt (by cases gv p 0 (d * c % 22) <;> decide) (rowX_lt p c ds)

theorem rowX_testBit (p c : ℕ) : ∀ (ds : List ℕ) (j : ℕ), j < ds.length →
    (rowX p c ds).testBit j = gv p 0 (ds.getD j 0 * c % 22)
  | [], j, h => by simp at h
  | d :: ds, j, h => by
    rw [rowX_cons, testBit_low_high (by cases gv p 0 (d * c % 22) <;> decide)]
    rcases j with _ | j
    · rw [if_pos (by norm_num), List.getD_cons_zero]; cases gv p 0 (d * c % 22) <;> rfl
    · rw [if_neg (by omega), Nat.add_sub_cancel, rowX_testBit p c ds j (by simp at h; omega)]; rfl

theorem row_lt (p g l c : ℕ) (ds : List ℕ) : row p g l c ds < 2 ^ (ds.length + ds.length * (p - 1)) :=
  low_high_lt (rowL_lt p g l c ds) (rowX_lt p c ds)

/-- the time that bit `τ` of a row stands for -/
def tm (p g : ℕ) (ds : List ℕ) (τ : ℕ) : ℕ :=
  if τ < ds.length * (p - 1) then yv p (g ^ (τ % (p - 1)) % p) (ds.getD (τ / (p - 1)) 0)
  else yv p 0 (ds.getD (τ - ds.length * (p - 1)) 0)

/-- A bit of a row is a good time for every speed `g ^ l` mod `p` whose digit acts like `c` on the time digits. -/
theorem row_good {p g l c : ℕ} (hp : p.Prime) (h11 : 11 < p) {ds : List ℕ} (hds : ∀ d ∈ ds, d < 22)
    {y : ℕ} (hdc : ∀ d ∈ ds, d * y % 22 = d * c % 22) (hy : y % p = g ^ l % p) (hl : l < p - 1)
    {τ : ℕ} (hτ : τ < ds.length + ds.length * (p - 1)) (hb : (row p g l c ds).testBit τ = true) :
    2 * p ≤ tm p g ds τ * y % (22 * p) ∧ tm p g ds τ * y % (22 * p) ≤ 20 * p := by
  have hc := coprime22 hp h11
  have hp0 : 0 < p := hp.pos
  have hgd : ∀ j, ds.getD j 0 < 22 := by
    intro j
    rw [List.getD_eq_getElem?_getD]
    cases h : ds[j]? with
    | none => simp
    | some d => simpa using hds d (List.mem_of_getElem? h)
  have hgm : ∀ j, ds.getD j 0 * y % 22 = ds.getD j 0 * c % 22 := by
    intro j
    rw [List.getD_eq_getElem?_getD]
    cases h : ds[j]? with
    | none => simp
    | some d => simpa using hdc d (List.mem_of_getElem? h)
  change (rowL p g l c ds + rowX p c ds * 2 ^ (ds.length * (p - 1))).testBit τ = true at hb
  rw [testBit_low_high (rowL_lt p g l c ds)] at hb
  unfold tm
  split_ifs at hb ⊢ with h1
  · rw [rowL_testBit p g l c (by omega) ds τ h1, seg_testBit (Nat.mod_lt _ (by omega)),
      base_testBit (by have := Nat.mod_lt τ (show 0 < p - 1 by omega); omega)] at hb
    set k := τ % (p - 1)
    set d := ds.getD (τ / (p - 1)) 0
    have hk : g ^ k % p < p := Nat.mod_lt _ hp0
    refine win_of_gv hc hp0 (Nat.mod_lt _ hp0) (Nat.mod_lt _ (by norm_num)) ?_ ?_ hb
    · rw [Nat.mul_mod, yv_modp hk, hy, ← Nat.mul_mod, ← pow_add, Nat.add_comm]
    · rw [Nat.mul_mod, yv_mod22 hc (hgd _), Nat.mul_mod_mod, hgm]
  · rw [rowX_testBit p c ds _ (by omega)] at hb
    refine win_of_gv hc hp0 hp0 (Nat.mod_lt _ (by norm_num)) ?_ ?_ hb
    · rw [Nat.mul_mod, yv_modp hp0, Nat.zero_mul, Nat.zero_mod]
    · rw [Nat.mul_mod, yv_mod22 hc (hgd _), Nat.mul_mod_mod, hgm]

/-- `n` lanes of width `W`, lane `i` holding `f i`. -/
def pkW (W n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, f i * 2 ^ (W * i)

theorem pkW_lt {W n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ W) : pkW W n f < 2 ^ (W * n) := by
  induction n with
  | zero => simp [pkW]
  | succ n ih =>
    have h1 := ih fun i hi => hf i (by omega)
    have h2 := hf n (by omega)
    have e : pkW W (n + 1) f = pkW W n f + f n * 2 ^ (W * n) := Finset.sum_range_succ _ _
    rw [e, Nat.mul_succ, pow_add]
    nlinarith [Nat.mul_le_mul_right (2 ^ (W * n)) (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h2)),
      Nat.mul_le_mul_right (2 ^ (W * n)) (Nat.succ_le_of_lt h2)]

theorem pkW_testBit {W n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ W) {i r : ℕ} (hi : i < n)
    (hr : r < W) : (pkW W n f).testBit (W * i + r) = (f i).testBit r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e : pkW W (n + 1) f = 2 ^ (W * n) * f n + pkW W n f := by
      unfold pkW; rw [Finset.sum_range_succ]; ring
    rw [e, Nat.testBit_two_pow_mul_add _ (pkW_lt fun a ha => hf a (by omega))]
    rcases Nat.lt_or_ge i n with h | h
    · have : W * (i + 1) ≤ W * n := Nat.mul_le_mul_left W h
      rw [Nat.mul_succ] at this
      rw [if_pos (by omega)]
      exact ih (fun a ha => hf a (by omega)) h
    · obtain rfl : i = n := by omega
      rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem rep_eq {W : ℕ} (hW : 0 < W) (n : ℕ) : rep W n = ∑ i ∈ Finset.range n, 2 ^ (W * i) := by
  change (2 ^ (W * n) - 1) / (2 ^ W - 1) = _
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have : (∑ i ∈ Finset.range n, 2 ^ (W * i)) * (2 ^ W - 1) = 2 ^ (W * n) - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_mul, ih, Nat.mul_succ, pow_add, Nat.mul_sub]
      have h1 : 1 ≤ 2 ^ (W * n) := Nat.one_le_two_pow
      have h4 : 2 ^ (W * n) * 1 ≤ 2 ^ (W * n) * 2 ^ W := Nat.mul_le_mul_left _ (by omega)
      omega
  rw [← this]
  exact Nat.mul_div_cancel _ (by omega)

/-- Repeating a block of `A` lanes `m` times. -/
theorem pkW_mul_rep {W A : ℕ} (hW : 0 < W) (hA : 0 < A) (m : ℕ) (f : ℕ → ℕ) :
    pkW W A f * rep (W * A) m = pkW W (A * m) fun i => f (i % A) := by
  rw [rep_eq (Nat.mul_pos hW hA)]
  induction m with
  | zero => simp [pkW]
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    unfold pkW
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    beta_reduce
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt this, Nat.mul_add, pow_add, Nat.mul_assoc W A m]
    ring

theorem eq_pkW (W : ℕ) : ∀ (N X : ℕ), X % 2 ^ (W * N) = pkW W N fun v => X / 2 ^ (W * v) % 2 ^ W
  | 0, X => by simp [pkW, Nat.mod_one]
  | N + 1, X => by
    have e : ∀ f : ℕ → ℕ, pkW W (N + 1) f = pkW W N f + f N * 2 ^ (W * N) :=
      fun f => Finset.sum_range_succ _ _
    rw [e, ← eq_pkW W N X, Nat.mul_succ, pow_add, Nat.mod_mul]; ring

theorem rep_mul {W : ℕ} (hW : 0 < W) (N c : ℕ) : rep W N * c = pkW W N fun _ => c := by
  rw [rep_eq hW, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _

/-- The guard bit of a lane says that the lane is not empty. -/
theorem guard_bit {w N X v : ℕ} (hX : X < 2 ^ ((w + 1) * N))
    (htop : ∀ v < N, X.testBit ((w + 1) * v + w) = false) (hv : v < N)
    (h : (X + rep (w + 1) N * (2 ^ w - 1)).testBit ((w + 1) * v + w) = true) :
    ∃ j < w, X.testBit ((w + 1) * v + j) = true := by
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hX' : X = pkW (w + 1) N fun v => X / 2 ^ ((w + 1) * v) % 2 ^ (w + 1) := by
    rw [← eq_pkW, Nat.mod_eq_of_lt hX]
  have hlane : ∀ v j, j < w + 1 → (X / 2 ^ ((w + 1) * v) % 2 ^ (w + 1)).testBit j =
      X.testBit ((w + 1) * v + j) := by
    intro v j hj
    rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_div_two_pow,
      Nat.add_comm]
  have hsmall : ∀ v < N, X / 2 ^ ((w + 1) * v) % 2 ^ (w + 1) < 2 ^ w := by
    intro v hv
    have h1 := hlane v w (by omega)
    rw [htop v hv, Nat.testBit_eq_decide_div_mod_eq] at h1
    have h2 : X / 2 ^ ((w + 1) * v) % 2 ^ (w + 1) < 2 ^ (w + 1) := Nat.mod_lt _ (by positivity)
    generalize X / 2 ^ ((w + 1) * v) % 2 ^ (w + 1) = x at *
    by_contra hge
    have h3 : x / 2 ^ w = 1 := by
      rw [pow_succ] at h2
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [h3] at h1
    exact absurd h1 (by decide)
  have hsum : X + rep (w + 1) N * (2 ^ w - 1) =
      pkW (w + 1) N fun v => X / 2 ^ ((w + 1) * v) % 2 ^ (w + 1) + (2 ^ w - 1) := by
    rw [rep_mul (by omega)]
    conv_lhs => rw [hX']
    unfold pkW
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, pkW_testBit (fun i hi => by
    have h1 := hsmall i hi
    have h2 : 2 ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
    omega) hv (by omega)] at h
  have hne : X / 2 ^ ((w + 1) * v) % 2 ^ (w + 1) ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_add, Nat.testBit_lt_two_pow (by omega)] at h
    exact absurd h (by decide)
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hne
  have hjw : j < w := by
    by_contra hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hsmall v hv)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hj
    exact absurd hj (by decide)
  exact ⟨j, hjw, by rw [← hlane v j (by omega)]; exact hj⟩

/-! #### Soundness: level 2 -/

/-- Lane `v` of a block word holds the row of the binary digit of `v` with weight `q`. -/
theorem blk2_bit {W N q m r0 r1 v j : ℕ} (hW : 0 < W) (hq : 0 < q) (h0 : r0 < 2 ^ W)
    (h1 : r1 < 2 ^ W) (hv : v < N) (hN : N ≤ 2 * q * m) (hj : j < W) :
    (blk2 W N q m r0 r1).testBit (W * v + j) = ((if v / q % 2 = 0 then r0 else r1) : ℕ).testBit j := by
  let f : ℕ → ℕ := fun d => if d = 0 then r0 else r1
  have hf : ∀ d, f d < 2 ^ W := by
    intro d; simp only [f]; split
    · exact h0
    · exact h1
  have hc : ∀ r, r * rep W q = pkW W q fun _ => r := by
    intro r; rw [rep_eq hW]; unfold pkW; rw [Finset.mul_sum]
  have e1 : r0 * rep W q + r1 * rep W q * 2 ^ (W * q) = pkW W (q * 2) fun i => f (i / q) := by
    rw [hc, hc]
    unfold pkW
    rw [show q * 2 = q + q by ring, Finset.sum_range_add, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      simp only [f, Nat.div_eq_of_lt this, if_true]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      have hd : (q + i) / q = 1 := by
        rw [Nat.add_div_left _ hq, Nat.div_eq_of_lt this]
      simp only [f, hd]
      rw [Nat.mul_add, pow_add]; simp; ring
  have e2 : blk2 W N q m r0 r1 = (pkW W (q * 2 * m) fun i => f (i % (q * 2) / q)) % 2 ^ (W * N) := by
    rw [← pkW_mul_rep hW (by omega : 0 < q * 2) m (fun i => f (i / q)), ← e1]
    change (_ * rep (W * q * 2) m) % 2 ^ (W * N) = _
    rw [Nat.mul_assoc W q 2]
    rfl
  have hlt : W * v + j < W * N := by
    have : W * (v + 1) ≤ W * N := Nat.mul_le_mul_left W hv
    rw [Nat.mul_succ] at this; omega
  have hv' : v < q * 2 * m := by
    have : 2 * q * m = q * 2 * m := by ring
    omega
  rw [e2, Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and,
    pkW_testBit (fun i _ => hf _) hv' hj]
  have : v % (q * 2) / q = v / q % 2 := Nat.mod_mul_right_div_self v q 2
  rw [this]

theorem blk2_lt (W N q m r0 r1 : ℕ) : blk2 W N q m r0 r1 < 2 ^ (W * N) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem row2_lt {p : ℕ} (hp : 0 < p) (g l b : ℕ) : row p g l b [0, 11] < 2 ^ (2 * p) := by
  have h := row_lt p g l b [0, 11]
  rcases p with _ | p
  · omega
  · simp only [List.length_cons, List.length_nil] at h
    calc _ < _ := h
      _ = 2 ^ (2 * (p + 1)) := by congr 1; omega

theorem lanes_nil (p g i : ℕ) : lanes p g [] i = 2 ^ (lw p * 1024) - 1 := rfl

theorem lanes_cons (p g l : ℕ) (ls : List ℕ) (i : ℕ) :
    lanes p g (l :: ls) i = (blk2 (lw p) 1024 (2 ^ i) (2 ^ (9 - i)) (row p g l 0 [0, 11]) (row p g l 1 [0, 11])) &&&
      lanes p g ls (i + 1) := rfl

theorem lanes_lt (p g : ℕ) : ∀ (ls : List ℕ) (i : ℕ), lanes p g ls i < 2 ^ (lw p * 1024)
  | [], i => by rw [lanes_nil]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  | l :: ls, i => by
    rw [lanes_cons]; exact lt_of_le_of_lt Nat.and_le_left (blk2_lt _ _ _ _ _ _)

theorem lw_eq (p : ℕ) : lw p = 2 * p + 1 := rfl

/-- a lane bit below the guard: every speed's row has that time -/
theorem lanes_bit (p g : ℕ) (hp : 0 < p) {v j : ℕ} (hv : v < 1024) (hj : j < 2 * p) :
    ∀ (ls : List ℕ) (i : ℕ), i + ls.length ≤ 10 → (lanes p g ls i).testBit (lw p * v + j) = true →
      ∀ k (hk : k < ls.length), (row p g ls[k] ((v >>> (i + k)) % 2) [0, 11]).testBit j = true
  | [], i, _, _, k, hk => by simp at hk
  | l :: ls, i, hi, h, k, hk => by
    rw [lanes_cons, Nat.testBit_and, Bool.and_eq_true] at h
    simp only [List.length_cons] at hi
    rw [blk2_bit (by rw [lw_eq]; omega) (Nat.two_pow_pos _) (lt_of_lt_of_le (row2_lt (by omega) g l 0)
      (Nat.pow_le_pow_right (by norm_num) (by rw [lw_eq]; omega))) (lt_of_lt_of_le (row2_lt (by omega) g l 1)
      (Nat.pow_le_pow_right (by norm_num) (by rw [lw_eq]; omega))) hv
      (by rw [← pow_succ', ← pow_add, show i + 1 + (9 - i) = 10 by omega]; norm_num) (by rw [lw_eq]; omega)] at h
    rcases k with _ | k
    · simp only [List.getElem_cons_zero, Nat.add_zero, Nat.shiftRight_eq_div_pow]
      have h1 := h.1
      have hb : v / 2 ^ i % 2 = 0 ∨ v / 2 ^ i % 2 = 1 := by omega
      rcases hb with hb | hb
      · rw [if_pos hb] at h1; rw [hb]; exact h1
      · rw [if_neg (by omega)] at h1; rw [hb]; exact h1
    · simp only [List.getElem_cons_succ]
      have := lanes_bit p g hp hv hj ls (i + 1) (by omega) h.2 k (by simpa using hk)
      rwa [show i + 1 + k = i + (k + 1) by omega] at this

theorem lanes_top (p g : ℕ) (hp : 0 < p) {v : ℕ} (hv : v < 1024) :
    ∀ (ls : List ℕ), ls ≠ [] → ls.length ≤ 10 → (lanes p g ls 0).testBit (lw p * v + 2 * p) = false
  | [], h, _ => absurd rfl h
  | l :: ls, _, hl => by
    rw [lanes_cons, Nat.testBit_and]
    simp only [List.length_cons] at hl
    rw [blk2_bit (by rw [lw_eq]; omega) (Nat.two_pow_pos _) (lt_of_lt_of_le (row2_lt (by omega) g l 0)
      (Nat.pow_le_pow_right (by norm_num) (by rw [lw_eq]; omega))) (lt_of_lt_of_le (row2_lt (by omega) g l 1)
      (Nat.pow_le_pow_right (by norm_num) (by rw [lw_eq]; omega))) hv
      (by norm_num) (by rw [lw_eq]; omega)]
    split
    · rw [Nat.testBit_lt_two_pow (row2_lt (by omega) g l 0)]; rfl
    · rw [Nat.testBit_lt_two_pow (row2_lt (by omega) g l 1)]; rfl

theorem guard_lanes (p g : ℕ) (hp : 0 < p) {ls : List ℕ} (hne : ls ≠ []) (hl : ls.length ≤ 10) {v : ℕ}
    (hv : v < 1024) (h : (guard p (lanes p g ls 0)).testBit (lw p * v) = true) :
    ∃ j < 2 * p, (lanes p g ls 0).testBit (lw p * v + j) = true := by
  have e : guard p (lanes p g ls 0) =
      ((lanes p g ls 0 + rep (2 * p + 1) 1024 * (2 ^ (2 * p) - 1)) >>> (2 * p)) &&& rep (2 * p + 1) 1024 := rfl
  rw [e, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at h
  have h1 := h.1
  rw [show 2 * p + lw p * v = (2 * p + 1) * v + 2 * p by rw [lw_eq]; ring] at h1
  have := guard_bit (w := 2 * p) (N := 1024) (X := lanes p g ls 0) (by rw [← lw_eq]; exact lanes_lt p g ls 0)
    (fun u hu => by rw [← lw_eq]; exact lanes_top p g hp hu ls hne hl) hv h1
  rw [lw_eq]; exact this

theorem alwN_eq (p : ℕ) : ∀ n, alwN p n = pkW (lw p) n fun v => (okPop v).toNat
  | 0 => by simp [alwN, pkW]
  | n + 1 => by
    have e : alwN p (n + 1) = alwN p n + (bif okPop n then 2 ^ (lw p * n) else 0) := rfl
    rw [e, alwN_eq p n]
    unfold pkW
    rw [Finset.sum_range_succ]
    cases h : okPop n <;> simp [h]

theorem alw_bit (p : ℕ) {v : ℕ} (hv : v < 1024) : (alw p).testBit (lw p * v) = okPop v := by
  unfold alw
  rw [alwN_eq, show lw p * v = lw p * v + 0 by rfl,
    pkW_testBit (fun i _ => by cases okPop i <;> simp [lw_eq]) hv
      (by rw [lw_eq]; omega)]
  cases okPop v <;> rfl

theorem xor_land_bit (d H e : ℕ) : (Nat.xor d (Nat.land d H)).testBit e = (d.testBit e && !H.testBit e) := by
  change (d ^^^ (d &&& H)).testBit e = _
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases d.testBit e <;> cases H.testBit e <;> rfl

/-! #### Soundness: the lift check -/

/-- the parity vector of a list of speeds -/
def pcode : List ℕ → ℕ
  | [] => 0
  | y :: ys => y % 2 + 2 * pcode ys

theorem pcode_lt : ∀ ys : List ℕ, pcode ys < 2 ^ ys.length
  | [] => by simp [pcode]
  | y :: ys => by
    have := pcode_lt ys
    simp only [pcode, List.length_cons, pow_succ]
    omega

theorem pcode_bit : ∀ (ys : List ℕ) (k : ℕ) (hk : k < ys.length), (pcode ys >>> k) % 2 = ys[k] % 2
  | y :: ys, 0, _ => by simp only [pcode, Nat.shiftRight_zero, List.getElem_cons_zero]; omega
  | y :: ys, k + 1, hk => by
    have e2 : pcode (y :: ys) >>> (k + 1) = pcode ys >>> k := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_succ', ← Nat.div_div_eq_div_mul]
      congr 1
      simp only [pcode]; omega
    rw [e2, List.getElem_cons_succ]; exact pcode_bit ys k (by simpa using hk)

theorem popc_eq (v : ℕ) : popc v = 0 + (v >>> 0) % 2 + (v >>> 1) % 2 + (v >>> 2) % 2 + (v >>> 3) % 2 +
    (v >>> 4) % 2 + (v >>> 5) % 2 + (v >>> 6) % 2 + (v >>> 7) % 2 + (v >>> 8) % 2 + (v >>> 9) % 2 := rfl

theorem okPop_pcode {ys : List ℕ} (h10 : ys.length = 10) (h1 : 1 ≤ ys.countP (2 ∣ ·))
    (h8 : ys.countP (2 ∣ ·) ≤ 8) : okPop (pcode ys) = true := by
  match ys, h10 with
  | [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9], _ =>
    unfold okPop
    rw [popc_eq]
    have b := fun k (hk : k < 10) => pcode_bit [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9] k hk
    rw [b 0 (by norm_num), b 1 (by norm_num), b 2 (by norm_num), b 3 (by norm_num), b 4 (by norm_num),
      b 5 (by norm_num), b 6 (by norm_num), b 7 (by norm_num), b 8 (by norm_num), b 9 (by norm_num)]
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at h1 h8
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Bool.and_eq_true, Nat.ble_eq]
    have e : ∀ y : ℕ, (if 2 ∣ y then 1 else 0) + y % 2 = 1 := by
      intro y; split_ifs with h
      · have := Nat.mod_eq_zero_of_dvd h; omega
      · have : y % 2 ≠ 0 := fun h' => h (Nat.dvd_of_mod_eq_zero h'); omega
    have := e y0; have := e y1; have := e y2; have := e y3; have := e y4; have := e y5; have := e y6
    have := e y7; have := e y8; have := e y9
    omega

/-- facts about a speed list with the given logarithms -/
theorem spd_facts {p g : ℕ} {ls ys : List ℕ} (hl : ls.length = 10) (hls : ∀ i ∈ ls, i < p / 2)
    (hys : ys.map (· % p) = ls.map (fun i => g ^ i % p)) :
    ys.length = 10 ∧ (∀ k (hk : k < 10), ys[k]'(by have := congrArg List.length hys; simp at this; omega) % p =
      g ^ (ls[k]'(by omega)) % p) ∧ ∀ k (hk : k < 10), ls[k]'(by omega) < p / 2 := by
  have hlen : ys.length = 10 := by
    have := congrArg List.length hys; simp only [List.length_map] at this; omega
  refine ⟨hlen, fun k hk => ?_, fun k hk => hls _ (List.getElem_mem (by omega))⟩
  have := congrArg (fun l => l[k]?) hys
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
  simpa using this

/-- level 2: the lane of the parity vector of `ys` is not empty -/
theorem lane_win {p g : ℕ} (hp : p.Prime) (h11 : 11 < p) {ls ys : List ℕ} (hl : ls.length = 10)
    (hls : ∀ i ∈ ls, i < p / 2) (hys : ys.map (· % p) = ls.map (fun i => g ^ i % p))
    (hG : (guard p (lanes p g ls 0)).testBit (lw p * pcode ys) = true) : Win p ys := by
  obtain ⟨hlen, hres, hlk⟩ := spd_facts hl hls hys
  have hp0 : 0 < p := hp.pos
  have hv1024 : pcode ys < 1024 := by have := pcode_lt ys; rw [hlen] at this; exact this
  obtain ⟨j, hj, hjb⟩ := guard_lanes p g hp0 (by intro h; rw [h] at hl; simp at hl) (by omega) hv1024 hG
  have hrow := lanes_bit p g hp0 hv1024 hj ls 0 (by omega) hjb
  refine ⟨tm p g [0, 11] j, fun y hy => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  rw [hlen] at hk
  have h1 := hrow k (by omega)
  rw [Nat.zero_add, pcode_bit ys k (by omega)] at h1
  refine row_good hp h11 (by simp) (fun d hd => ?_) (hres k hk) (by have := hlk k hk; omega) (by simp; omega) h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · simp
  · omega

/-! #### Soundness of the lift used inside the search -/

theorem ins_perm (x : ℕ) : ∀ l : List ℕ, (ins x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    change (bif Nat.ble x y then x :: y :: ys else y :: ins x ys).Perm _
    cases Nat.ble x y
    · exact ((ins_perm x ys).cons y).trans (List.Perm.swap x y ys)
    · exact List.Perm.refl _

theorem isort_perm : ∀ l : List ℕ, (isort l).Perm l
  | [] => List.Perm.refl _
  | x :: l => by
    change (ins x (isort l)).Perm _
    exact (ins_perm x _).trans ((isort_perm l).cons x)

/-- the lift property of one list of logarithms -/
def LL (p g : ℕ) (ls : List ℕ) : Prop :=
  ∀ ys : List ℕ, ys.map (· % p) = ls.map (fun i => g ^ i % p) → Allowed ys → Win p ys

/-- the lift property for the speed lists with parity code `v` -/
def LLv (p g : ℕ) (ls : List ℕ) (v : ℕ) : Prop :=
  ∀ ys : List ℕ, ys.map (· % p) = ls.map (fun i => g ^ i % p) → Allowed ys → pcode ys = v → Win p ys

theorem map_perm_pull {f φ : ℕ → ℕ} {ls L : List ℕ} (h : ls.Perm L) :
    ∀ ys : List ℕ, ys.map f = ls.map φ → ∃ ys' : List ℕ, ys'.Perm ys ∧ ys'.map f = L.map φ := by
  induction h with
  | nil => intro ys hy; exact ⟨ys, List.Perm.refl _, hy⟩
  | cons x _ ih =>
    intro ys hy
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hy
      obtain ⟨ys', hp, hm⟩ := ih ys hy.2
      exact ⟨y :: ys', hp.cons y, by rw [List.map_cons, hm, hy.1, List.map_cons]⟩
  | swap x y l =>
    intro ys hy
    match ys, hy with
    | [], hy => simp at hy
    | [_], hy => simp at hy
    | a :: b :: r, hy =>
      simp only [List.map_cons, List.cons.injEq] at hy
      exact ⟨b :: a :: r, List.Perm.swap a b r, by simp only [List.map_cons, hy.1, hy.2.1, hy.2.2]⟩
  | trans _ _ ih1 ih2 =>
    intro ys hy
    obtain ⟨y1, hp1, hm1⟩ := ih1 ys hy
    obtain ⟨y2, hp2, hm2⟩ := ih2 y1 hm1
    exact ⟨y2, hp2.trans hp1, hm2⟩

theorem LL_perm {p g : ℕ} {ls L : List ℕ} (h : ls.Perm L) (hL : LL p g L) : LL p g ls := by
  intro ys hy ha
  obtain ⟨ys', hp, hm⟩ := map_perm_pull h ys hy
  exact Win.perm hp (hL ys' hm (Allowed.perm hp.symm ha))

theorem vmask_bit {p : ℕ} {v : ℕ} : ∀ Vs : List ℕ, (vmask p Vs).testBit (lw p * v) = true → v ∈ Vs
  | [], h => by change (0 : ℕ).testBit _ = true at h; simp at h
  | u :: Vs, h => by
    change (2 ^ (lw p * u) ||| vmask p Vs).testBit (lw p * v) = true at h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | h
    · have : u = v := Nat.eq_of_mul_eq_mul_left (by rw [lw_eq]; omega) h
      subst this; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (vmask_bit Vs h)

/-- A hard list: every empty allowed lane is in `Vs`, and the parity vectors in `Vs` are settled otherwise. -/
theorem hardLL {p g : ℕ} (hp : p.Prime) (h11 : 11 < p) {L Vs : List ℕ} (hl : L.length = 10)
    (hls : ∀ i ∈ L, i < p / 2) (hz : zcov p g L Vs = true) (hv : ∀ v ∈ Vs, LLv p g L v) : LL p g L := by
  intro ys hys ha
  obtain ⟨hlen, -, -⟩ := spd_facts hl hls hys
  have ha' := ha
  obtain ⟨c1, c2, -, -⟩ := ha
  have hv1024 : pcode ys < 1024 := by have := pcode_lt ys; rw [hlen] at this; exact this
  have hok : okPop (pcode ys) = true := okPop_pcode hlen c1 c2
  by_cases hG : (guard p (lanes p g L 0)).testBit (lw p * pcode ys) = true
  · exact lane_win hp h11 hl hls hys hG
  · rw [Bool.not_eq_true] at hG
    have hzb : (zmask p g L).testBit (lw p * pcode ys) = true := by
      unfold zmask; rw [xor_land_bit, alw_bit p hv1024, hok, hG]; rfl
    have hvm : (vmask p Vs).testBit (lw p * pcode ys) = true := by
      unfold zcov at hz
      have h0 := Nat.eq_of_beq_eq_true hz
      have := congrArg (fun x => x.testBit (lw p * pcode ys)) h0
      simp only [xor_land_bit, hzb, Nat.zero_testBit, Bool.true_and, Bool.not_eq_false'] at this
      exact this
    exact hv _ (vmask_bit Vs hvm) ys hys ha' rfl

/-- a list settled by the parity lanes alone -/
theorem fast_LL {p g : ℕ} (hp : p.Prime) (h11 : 11 < p) {ls : List ℕ} (hl : ls.length = 10)
    (hls : ∀ i ∈ ls, i < p / 2) (h : fastOK p g ls = true) : LL p g ls := by
  refine hardLL hp h11 (Vs := []) hl hls ?_ (by simp)
  have h0 : zmask p g ls = 0 := Nat.eq_of_beq_eq_true h
  change Nat.beq (Nat.xor (zmask p g ls) (Nat.land (zmask p g ls) (vmask p []))) 0 = true
  rw [h0]; change Nat.beq (Nat.xor 0 (Nat.land 0 0)) 0 = true; rfl

/-- The lift inside the search, with the hard lists given abstractly. -/
theorem liftH_spec {p g : ℕ} (hp : p.Prime) (h11 : 11 < p) {HL : List (List ℕ)}
    (hHL : ∀ L ∈ HL, LL p g L) : LogLiftSpec p g (liftH p g HL) := by
  intro ls hl hls hlift ys hys ha
  unfold liftH at hlift
  rcases Bool.or_eq_true_iff.mp hlift with hf | he
  · exact fast_LL hp h11 hl hls hf ys hys ha
  · exact LL_perm (isort_perm ls).symm (hHL _ (List.elem_iff.mp he)) ys hys ha

end L11


/-! ### Canonical certificates: from `canonOK` to a time mod `22p` -/

/-- the folded residue mod `2p`: `min x (2p - x)` -/
def fold2 (p x : ℕ) : ℕ := min x (2 * p - x)

/-- insertion sort, kernel friendly -/
def ins2 (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins2 x ys

def sort2 : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins2 x (sort2 xs)

/-- the canonical certificate: after multiplying by `w` mod `2p`, the residues are `±1, ..., ±10`, each absolute value once -/
def canonOK (p w : ℕ) (μs : List ℕ) : Bool :=
  sort2 (μs.map fun μ => fold2 p (w * μ % (2 * p))) == [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

theorem ins2_perm (x : ℕ) : ∀ l : List ℕ, (ins2 x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold ins2
    split_ifs
    · exact List.Perm.refl _
    · exact ((ins2_perm x ys).cons y).trans (List.Perm.swap x y ys)

theorem sort2_perm : ∀ l : List ℕ, (sort2 l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (ins2_perm x (sort2 xs)).trans ((sort2_perm xs).cons x)

/-- if `a + b` is a multiple of `n` and `b` is not, then `a % n = n - b % n` -/
theorem mod_neg {n a b : ℕ} (hn : 0 < n) (h : (a + b) % n = 0) (hb : b % n ≠ 0) :
    a % n = n - b % n := by
  rw [Nat.add_mod] at h
  have h1 := Nat.mod_lt a hn
  have h2 := Nat.mod_lt b hn
  generalize a % n = u at *
  generalize b % n = v at *
  rcases Nat.lt_or_ge (u + v) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h; omega

/-- the window `[2p, 20p]` mod `22p` is symmetric under negation -/
theorem window_neg {p b c : ℕ} (hp : 0 < p) (h : (b + c) % (22 * p) = 0)
    (hc : 2 * p ≤ c % (22 * p) ∧ c % (22 * p) ≤ 20 * p) :
    2 * p ≤ b % (22 * p) ∧ b % (22 * p) ≤ 20 * p := by
  have e := mod_neg (by omega) h (by omega)
  omega

theorem canon_win {p w : ℕ} (hp : p.Prime) (h55 : 55 < p) (hw : Nat.Coprime w (2 * p)) {ys : List ℕ}
    (hc : canonOK p w (ys.map (· % (2 * p))) = true) (ha : Allowed ys) : Win p ys := by
  clear hw
  have hp0 : 0 < p := hp.pos
  have h2p : 0 < 2 * p := by omega
  -- the folded values
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ, ∀ y, x y = w * (y % (2 * p)) % (2 * p) := ⟨_, fun _ => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ y, f y = fold2 p (x y) := ⟨_, fun _ => rfl⟩
  have hmap : (ys.map (· % (2 * p))).map (fun μ => fold2 p (w * μ % (2 * p))) = ys.map f := by
    rw [List.map_map]
    apply List.map_congr_left
    intro y _
    simp only [Function.comp, hf, hx]
  have hs : sort2 (ys.map f) = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by
    unfold canonOK at hc
    rw [hmap] at hc
    exact beq_iff_eq.mp hc
  have hperm : (ys.map f).Perm [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by
    have := sort2_perm (ys.map f)
    rw [hs] at this
    exact this.symm
  have hnd : (ys.map f).Nodup := hperm.nodup_iff.mpr (by decide)
  have hrange : ∀ y ∈ ys, 1 ≤ f y ∧ f y ≤ 10 := by
    intro y hy
    have := hperm.mem_iff.mp (List.mem_map_of_mem hy)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  have hlen : ys.length = 10 := by
    have := hperm.length_eq
    simpa using this
  have hinj := List.inj_on_of_nodup_map hnd
  -- the unit `W`: `w` mod `2p`, `1` mod `11`
  have hp11 : p ≠ 11 := by omega
  have hcop : Nat.Coprime (2 * p) 11 :=
    Nat.Coprime.mul_left (by norm_num) ((Nat.coprime_primes hp (by norm_num)).mpr hp11)
  obtain ⟨W, hW1, hW2⟩ := Nat.chineseRemainder hcop w 1
  have hW11 : (W : ZMod 11) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff W 1 11).mpr hW2
    simpa using this
  -- the signed speeds
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, ∀ y, Y y = if x y ≤ 10 then W * y else W * y * (22 * p - 1) :=
    ⟨_, fun _ => rfl⟩
  have hneg : ((22 * p - 1 : ℕ) : ZMod 11) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 22 * p)]
    push_cast
    have : (22 : ZMod 11) = 0 := by decide
    rw [this]
    ring
  have hYcast : ∀ y, (Y y : ZMod 11) = 0 ↔ 11 ∣ y := by
    intro y
    rw [← ZMod.natCast_eq_zero_iff y 11, hY y]
    split_ifs
    · rw [Nat.cast_mul, hW11, one_mul]
    · rw [Nat.cast_mul, Nat.cast_mul, hW11, hneg, one_mul, mul_neg_one, neg_eq_zero]
  have hWy : ∀ y, W * y % (2 * p) = x y := by
    intro y
    rw [hx y, Nat.mul_mod_mod]
    exact Nat.ModEq.mul_right y hW1
  have hYmod : ∀ y ∈ ys, Y y % (2 * p) = f y := by
    intro y hy
    have hr := hrange y hy
    have hxl : x y < 2 * p := by rw [hx y]; exact Nat.mod_lt _ h2p
    rw [hf y] at hr ⊢
    unfold fold2 at hr ⊢
    rw [hY y]
    split_ifs with h10
    · rw [hWy y]
      omega
    · have hsum : (W * y * (22 * p - 1) + W * y) % (2 * p) = 0 := by
        have e : W * y * (22 * p - 1) + W * y = 2 * p * (11 * (W * y)) := by
          obtain ⟨q, hq⟩ : ∃ q, q = 22 * p - 1 := ⟨_, rfl⟩
          rw [← hq]
          have hq1 : q + 1 = 22 * p := by omega
          calc W * y * q + W * y = W * y * (q + 1) := by ring
            _ = 2 * p * (11 * (W * y)) := by rw [hq1]; ring
        rw [e]
        exact Nat.mul_mod_right _ _
      have hxy0 : W * y % (2 * p) ≠ 0 := by rw [hWy y]; omega
      rw [mod_neg h2p hsum hxy0, hWy y]
      omega
  -- the digits
  obtain ⟨E, hE0⟩ : ∃ E : ℕ → ZMod 11, ∀ j, E j =
      if h : ∃ y ∈ ys, f y = j then ((Y h.choose : ℕ) : ZMod 11) else 0 := ⟨_, fun _ => rfl⟩
  have hE : ∀ y ∈ ys, E (f y) = (Y y : ZMod 11) := by
    intro y hy
    have hex : ∃ y' ∈ ys, f y' = f y := ⟨y, hy, rfl⟩
    have hch := hex.choose_spec
    have hcy : hex.choose = y := hinj hch.1 hy hch.2
    rw [hE0, dif_pos hex]
    exact congrArg (fun z => ((Y z : ℕ) : ZMod 11)) hcy
  have hEi : ∀ y ∈ ys, ∃ i : Fin 10, i.val + 1 = f y := by
    intro y hy
    have := hrange y hy
    exact ⟨⟨f y - 1, by omega⟩, show f y - 1 + 1 = f y by omega⟩
  have hz : ∃ i : Fin 10, E (i.val + 1) = 0 := by
    obtain ⟨y, hy, h11⟩ := List.countP_pos_iff.mp (show 0 < ys.countP (11 ∣ ·) by
      have := ha.2.2.1; omega)
    obtain ⟨i, hi⟩ := hEi y hy
    refine ⟨i, ?_⟩
    rw [hi, hE y hy, hYcast]
    simpa using h11
  have hnz : ∃ i : Fin 10, E (i.val + 1) ≠ 0 := by
    by_contra hall
    have hall' : ∀ i : Fin 10, E (i.val + 1) = 0 := fun i => by
      by_contra h
      exact hall ⟨i, h⟩
    have hdv : ys.countP (11 ∣ ·) = ys.length := by
      rw [List.countP_eq_length]
      intro y hy
      obtain ⟨i, hi⟩ := hEi y hy
      have := hall' i
      rw [hi, hE y hy, hYcast] at this
      simpa using this
    have := ha.2.2.2
    omega
  obtain ⟨α, β, hab⟩ := LRCanon.canon_rescue (fun i => E (i.val + 1)) hz hnz
  -- the time
  have h11p : ¬ (11 ∣ p) := by
    intro h
    exact hp11 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h).symm
  refine ⟨LRTime.tm p α β * W, fun y hy => ?_⟩
  obtain ⟨i, hi⟩ := hEi y hy
  have hr := hrange y hy
  have hab' : α * E (f y) - β * ((f y : ℕ) : ZMod 11) ≠ 0 ∧
      α * E (f y) - β * ((f y : ℕ) : ZMod 11) ≠ -1 := by
    rw [← hi]; exact hab i
  rw [hE y hy] at hab'
  have htw := LRTime.time_window p h55 h11p α β (Y y) (f y) hr.1 hr.2 (hYmod y hy) hab'.1 hab'.2
  rw [hY y] at htw
  split_ifs at htw with h10
  · rwa [mul_assoc]
  · refine window_neg hp0 ?_ htw
    obtain ⟨q, hq⟩ : ∃ q, q = 22 * p - 1 := ⟨_, rfl⟩
    rw [← hq]
    have hq1 : q + 1 = 22 * p := by omega
    have e : LRTime.tm p α β * W * y + LRTime.tm p α β * (W * y * q) =
        22 * p * (LRTime.tm p α β * W * y) := by
      rw [← hq1]; ring
    rw [e]
    exact Nat.mul_mod_right _ _



namespace L11

/-- the residues mod `2p` of speeds with logarithms `L` and parity code `v` (bit `k` = parity of speed `k`) -/
def muA (p g : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | l :: L, v => (if g ^ l % p % 2 = v % 2 then g ^ l % p else g ^ l % p + p) :: muA p g L (v / 2)

theorem mod_two_p {p y : ℕ} (hp : 0 < p) (hp2 : p % 2 = 1) :
    y % (2 * p) = if y % p % 2 = y % 2 then y % p else y % p + p := by
  have h1 : y % (2 * p) % p = y % p := Nat.mod_mod_of_dvd y (Dvd.intro_left 2 rfl)
  have h2 : y % (2 * p) % 2 = y % 2 := Nat.mod_mod_of_dvd y (Dvd.intro _ rfl)
  have h3 : y % (2 * p) < 2 * p := Nat.mod_lt _ (by omega)
  have h4 := Nat.div_add_mod (y % (2 * p)) p
  rw [h1] at h4
  have h5 : y % (2 * p) / p < 2 := by
    rw [Nat.div_lt_iff_lt_mul hp]; omega
  have hq : y % (2 * p) = y % p ∨ y % (2 * p) = y % p + p := by
    generalize hd : y % (2 * p) / p = d at h4 h5
    rcases (show d = 0 ∨ d = 1 by omega) with h | h
    · subst h; rw [Nat.mul_zero, Nat.zero_add] at h4; exact Or.inl h4.symm
    · subst h; rw [Nat.mul_one] at h4; exact Or.inr (by omega)
  clear h4 h5 h1
  split_ifs with h6 <;> omega

theorem muA_eq {p g : ℕ} (hp : 0 < p) (hp2 : p % 2 = 1) : ∀ (ys L : List ℕ),
    ys.map (· % p) = L.map (fun i => g ^ i % p) → ys.map (· % (2 * p)) = muA p g L (pcode ys)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | y :: ys, l :: L, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have ih := muA_eq hp hp2 ys L h2
    have e1 : pcode (y :: ys) % 2 = y % 2 := by simp only [pcode]; omega
    have e2 : pcode (y :: ys) / 2 = pcode ys := by simp only [pcode]; omega
    simp only [List.map_cons, muA]
    refine congrArg₂ List.cons ?_ ?_
    · rw [mod_two_p hp hp2]
      simp only [e1, h1]
    · rw [e2]; exact ih

end L11



namespace L11

/-- a canonical certificate for the parity vector `v` of the list `L` settles the speeds with that parity vector -/
theorem canon_LLv {p g w : ℕ} (hp : p.Prime) (h55 : 55 < p) (hw : Nat.Coprime w (2 * p)) {L : List ℕ} {v : ℕ}
    (hc : canonOK p w (muA p g L v) = true) : LLv p g L v := by
  intro ys hys ha hv
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have e := muA_eq hp.pos hp2 ys L hys
  rw [hv] at e
  exact canon_win hp h55 hw (by rw [e]; exact hc) ha

end L11



/-! ### Small certificates: from `smallOK` to a time mod `22p` -/

/-- certificate for a hard case whose speeds mod 2p are, up to sign and the unit w, small numbers k (11 k < 2p), exactly
one of them a multiple of 11 -/
def smallOK (p w : ℕ) (μs ks : List ℕ) : Bool :=
  μs.length == 10 && ks.length == 10 &&
  (List.zip μs ks).all (fun x => decide (1 ≤ x.2) && decide (11 * x.2 < 2 * p) &&
      (w * x.1 % (2 * p) == x.2 || w * x.1 % (2 * p) == 2 * p - x.2)) &&
  (ks.filter (fun k => k % 11 == 0)).length == 1

/-- a filter of length one picks out exactly one position -/
theorem filter_one {P : ℕ → Bool} : ∀ l : List ℕ, (l.filter P).length = 1 →
    ∃ j < l.length, P (l.getD j 0) = true ∧ ∀ i < l.length, i ≠ j → P (l.getD i 0) = false
  | [], h => by simp at h
  | a :: l, h => by
    by_cases ha : P a = true
    · rw [List.filter_cons_of_pos ha, List.length_cons] at h
      have h0 : l.filter P = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [List.filter_eq_nil_iff] at h0
      refine ⟨0, by simp, by simpa using ha, fun i hi hi0 => ?_⟩
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have hi' : i' < l.length := by simp at hi; omega
      rw [List.getD_cons_succ, List.getD_eq_getElem _ _ hi']
      have := h0 l[i'] (List.getElem_mem hi')
      simpa using this
    · rw [List.filter_cons_of_neg ha] at h
      obtain ⟨j, hj, hPj, hrest⟩ := filter_one l h
      refine ⟨j + 1, by simp; omega, by simpa using hPj, fun i hi hij => ?_⟩
      cases i with
      | zero => simpa using ha
      | succ i' =>
        rw [List.getD_cons_succ]
        exact hrest i' (by simp at hi; omega) (by omega)

theorem nine_win {p w : ℕ} (hp : p.Prime) (h11 : 11 < p) (hw : Nat.Coprime w (2 * p)) {ys ks : List ℕ}
    (hc : smallOK p w (ys.map (· % (2 * p))) ks = true)
    (hj : ∀ y k, (y, k) ∈ ys.zip ks → k % 11 = 0 → y % 11 ≠ 0) : Win p ys := by
  clear hw
  have hp0 : 0 < p := hp.pos
  have h2p : 0 < 2 * p := by omega
  unfold smallOK at hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.length_map] at hc
  obtain ⟨⟨⟨hly, hlk⟩, hall⟩, hcnt⟩ := hc
  -- the speeds and the small residues by position
  obtain ⟨yv, hyv⟩ : ∃ yv : ℕ → ℕ, ∀ i, yv i = ys.getD i 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨kv, hkv⟩ : ∃ kv : ℕ → ℕ, ∀ i, kv i = ks.getD i 0 := ⟨_, fun _ => rfl⟩
  have hpos : ∀ i < 10, (1 ≤ kv i ∧ 11 * kv i < 2 * p) ∧
      (w * (yv i % (2 * p)) % (2 * p) = kv i ∨ w * (yv i % (2 * p)) % (2 * p) = 2 * p - kv i) := by
    intro i hi
    have hz : i < (List.zip (ys.map (· % (2 * p))) ks).length := by simp; omega
    have := hall _ (List.getElem_mem hz)
    rw [hyv i, hkv i, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    simpa only [List.getElem_zip, List.getElem_map] using this
  have hzip : ∀ i < 10, (yv i, kv i) ∈ ys.zip ks := by
    intro i hi
    have hz : i < (List.zip ys ks).length := by simp; omega
    have := List.getElem_mem hz
    rw [hyv i, hkv i, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    simpa only [List.getElem_zip] using this
  obtain ⟨j, hj10, hkj, hki⟩ := filter_one ks hcnt
  rw [hlk] at hj10 hki
  rw [← hkv j] at hkj
  simp only [beq_iff_eq] at hkj
  have hki' : ∀ i < 10, i ≠ j → kv i % 11 ≠ 0 := by
    intro i hi hij
    have := hki i hi hij
    rw [← hkv i] at this
    simpa using this
  -- the unit `W`: `w` mod `2p`, `1` mod `11`
  have hp11 : p ≠ 11 := by omega
  have hcop : Nat.Coprime (2 * p) 11 :=
    Nat.Coprime.mul_left (by norm_num) ((Nat.coprime_primes hp (by norm_num)).mpr hp11)
  obtain ⟨W, hW1, hW2⟩ := Nat.chineseRemainder hcop w 1
  have hW11 : (W : ZMod 11) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff W 1 11).mpr hW2
    simpa using this
  have hneg : ((22 * p - 1 : ℕ) : ZMod 11) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 22 * p)]
    push_cast
    have : (22 : ZMod 11) = 0 := by decide
    rw [this]
    ring
  have hWy : ∀ y, W * y % (2 * p) = w * (y % (2 * p)) % (2 * p) := by
    intro y
    rw [Nat.mul_mod_mod]
    exact Nat.ModEq.mul_right y hW1
  -- the signed speeds
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, ∀ i, Y i =
      if w * (yv i % (2 * p)) % (2 * p) = kv i then W * yv i else W * yv i * (22 * p - 1) :=
    ⟨_, fun _ => rfl⟩
  have hYcast : ∀ i, (Y i : ZMod 11) = 0 ↔ 11 ∣ yv i := by
    intro i
    rw [← ZMod.natCast_eq_zero_iff (yv i) 11, hY i]
    split_ifs
    · rw [Nat.cast_mul, hW11, one_mul]
    · rw [Nat.cast_mul, Nat.cast_mul, hW11, hneg, one_mul, mul_neg_one, neg_eq_zero]
  have hYmod : ∀ i < 10, Y i % (2 * p) = kv i := by
    intro i hi
    obtain ⟨⟨hk1, hk2⟩, hor⟩ := hpos i hi
    rw [hY i]
    split_ifs with h1
    · rw [hWy, h1]
    · have h2 : w * (yv i % (2 * p)) % (2 * p) = 2 * p - kv i := hor.resolve_left h1
      have hsum : (W * yv i * (22 * p - 1) + W * yv i) % (2 * p) = 0 := by
        have e : W * yv i * (22 * p - 1) + W * yv i = 2 * p * (11 * (W * yv i)) := by
          obtain ⟨q, hq⟩ : ∃ q, q = 22 * p - 1 := ⟨_, rfl⟩
          rw [← hq]
          have hq1 : q + 1 = 22 * p := by omega
          calc W * yv i * q + W * yv i = W * yv i * (q + 1) := by ring
            _ = 2 * p * (11 * (W * yv i)) := by rw [hq1]; ring
        rw [e]
        exact Nat.mul_mod_right _ _
      have hxy0 : W * yv i % (2 * p) ≠ 0 := by rw [hWy, h2]; omega
      rw [mod_neg h2p hsum hxy0, hWy, h2]
      omega
  -- the rescue
  have hmj : ((kv j : ℕ) : ZMod 11) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; omega
  have hm : ∀ i : Fin 10, i ≠ ⟨j, hj10⟩ → ((kv i.val : ℕ) : ZMod 11) ≠ 0 := by
    intro i hij
    rw [Ne, ZMod.natCast_eq_zero_iff]
    have := hki' i.val i.isLt (fun h => hij (Fin.ext h))
    omega
  have hej : ((Y j : ℕ) : ZMod 11) ≠ 0 := by
    rw [Ne, hYcast]
    have := hj (yv j) (kv j) (hzip j hj10) hkj
    omega
  obtain ⟨α, β, hab⟩ := LRNine.nine_rescue (fun i : Fin 10 => ((kv i.val : ℕ) : ZMod 11))
    (fun i : Fin 10 => ((Y i.val : ℕ) : ZMod 11)) ⟨j, hj10⟩ hmj hm hej
  -- the time
  refine ⟨LRTime.tm p α β * W, fun y hy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have hi10 : i < 10 := by omega
  have hyi : ys[i] = yv i := by rw [hyv i, List.getD_eq_getElem _ _ hi]
  rw [hyi]
  have hk2 := (hpos i hi10).1.2
  have hab' := hab ⟨i, hi10⟩
  have htw := LRNine.time_window' p α β (Y i) (kv i) hk2 (hYmod i hi10) hab'.1 hab'.2
  rw [hY i] at htw
  split_ifs at htw with h10
  · rwa [mul_assoc]
  · refine window_neg hp0 ?_ htw
    obtain ⟨q, hq⟩ : ∃ q, q = 22 * p - 1 := ⟨_, rfl⟩
    rw [← hq]
    have hq1 : q + 1 = 22 * p := by omega
    have e : LRTime.tm p α β * W * yv i + LRTime.tm p α β * (W * yv i * q) =
        22 * p * (LRTime.tm p α β * W * yv i) := by
      rw [← hq1]; ring
    rw [e]
    exact Nat.mul_mod_right _ _




/-! ### Class-restricted statements: the sieve for the patterns whose first ratio class lies in a range -/

/-- like `Blocks`, but only the classes from number `a` up to (not including) `hi` are checked -/
def BlocksTo (n BM : ℕ) (lift : List ℕ → Bool) (ds : List ℕ) (hi : ℕ) : ℕ → List (ℕ × List ℕ) → Prop
  | a, [] => hi ≤ a
  | a, (m, []) :: ms => seg n BM lift ds a m = true ∧ BlocksTo n BM lift ds hi (a + m) ms
  | a, (_, w :: ws) :: ms => Wins n BM lift (ds.take a) (ds.getD a 0) 0 (w :: ws) ∧ BlocksTo n BM lift ds hi (a + 1) ms

theorem BlocksTo.get {n BM : ℕ} {lift : List ℕ → Bool} {ds : List ℕ} {hi : ℕ} (hn0 : 0 < n) (hn : n < 255)
    (hβ : ((Finset.range n).filter fun j => bitAt BM j = true).card ≤ 127) (hds : ∀ d ∈ ds, d < n) :
    ∀ (ms : List (ℕ × List ℕ)) (a : ℕ), BlocksTo n BM lift ds hi a ms →
    ∀ k, a ≤ k → k < hi → ∀ hk : k < ds.length, ClsOK n BM lift (ds.take k) ds[k]
  | [], a, h, k, hak, hkh, hk => by have h' : hi ≤ a := h; omega
  | (m, []) :: ms, a, h, k, hak, hkh, hk => by
    rcases Nat.lt_or_ge k (a + m) with h1 | h1
    · have h2 := List.all_eq_true.mp h.1 (k - a) (List.mem_range.mpr (by omega))
      rw [show a + (k - a) = k by omega, show Nat.blt k ds.length = true from Nat.ble_eq.mpr hk] at h2
      have h3 : clsW n BM lift (ds.take k) (ds.getD k 0) 0 n = true := h2
      rw [List.getD_eq_getElem _ _ hk] at h3
      exact wins_ok hn0 hn hβ lift _ (hds _ (List.getElem_mem hk)) [n] ⟨h3, le_rfl⟩
    · exact BlocksTo.get hn0 hn hβ hds ms (a + m) h.2 k h1 hkh hk
  | (_, w :: ws) :: ms, a, h, k, hak, hkh, hk => by
    rcases Nat.eq_or_lt_of_le hak with rfl | h1
    · have h3 := h.1
      rw [List.getD_eq_getElem _ _ hk] at h3
      exact wins_ok hn0 hn hβ lift _ (hds _ (List.getElem_mem hk)) _ h3
    · exact BlocksTo.get hn0 hn hβ hds ms (a + 1) h.2 k h1 hkh hk

/-- `l` has entries `x, y` at two different places with `y = x + d` mod `n` -/
def PairL (n : ℕ) (l : List ℕ) (d : ℕ) : Prop := ∃ x y R, l.Perm (x :: y :: R) ∧ (x + d) % n = y

/-- the first class number (in the order `ds`) whose difference occurs in `l` lies in `[lo, hi)` -/
def First (n : ℕ) (ds : List ℕ) (lo hi : ℕ) (l : List ℕ) : Prop :=
  ∀ k, k < ds.length → PairL n l (ds.getD k 0) → (∀ k', k' < k → ¬ PairL n l (ds.getD k' 0)) → lo ≤ k ∧ k < hi

theorem diff_iff {n x y d : ℕ} (hx : x < n) (hy : y < n) (hd : d < n) :
    (y + n - x) % n = d ↔ (x + d) % n = y := by
  rcases Nat.lt_or_ge y x with h | h
  · rw [Nat.mod_eq_of_lt (show y + n - x < n by omega)]
    rcases Nat.lt_or_ge (x + d) n with h2 | h2
    · rw [Nat.mod_eq_of_lt h2]; omega
    · rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show y + n - x = (y - x) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show y - x < n by omega)]
    rcases Nat.lt_or_ge (x + d) n with h2 | h2
    · rw [Nat.mod_eq_of_lt h2]; omega
    · rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)]; omega

/-- a pair in a translate of `l` is a pair in `l` -/
theorem pairL_of_translate {n c x y : ℕ} {l M : List ℕ} (hn0 : 0 < n) (hl : ∀ i ∈ l, i < n)
    (h : (l.map fun i => (i + c) % n).Perm (x :: y :: M)) (hx : x < n) :
    PairL n l ((y + n - x) % n) := by
  have e : ((l.map fun i => (i + c) % n).map fun z => (z + (n - c % n)) % n) = l := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun i hi => ?_
    simp only [Function.comp, id]
    have h1 := Nat.div_add_mod c n
    have h2 := Nat.mod_lt c hn0
    rw [Nat.mod_add_mod, show i + c + (n - c % n) = i + n * (c / n + 1) by
      generalize c / n = q at *; generalize c % n = r at *; subst h1; ring_nf; omega]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hl i hi)]
  have h2 := h.map fun z => (z + (n - c % n)) % n
  rw [e, List.map_cons, List.map_cons] at h2
  refine ⟨_, _, _, h2, ?_⟩
  rw [← Nat.add_mod, show x + (n - c % n) + (y + n - x) = (y + (n - c % n)) + n by omega, Nat.add_mod_right]

theorem count_ofFn10 (y : Fin 10 → ℕ) (x : ℕ) :
    (List.ofFn y).count x = (Finset.univ.filter (fun i : Fin 10 => y i = x)).card := by
  have e : List.ofFn y = [y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7, y 8, y 9] := rfl
  have h : (Finset.univ.filter (fun i : Fin 10 => y i = x)).card =
      (if y 0 = x then 1 else 0) + (if y 1 = x then 1 else 0) + (if y 2 = x then 1 else 0) +
      (if y 3 = x then 1 else 0) + (if y 4 = x then 1 else 0) + (if y 5 = x then 1 else 0) +
      (if y 6 = x then 1 else 0) + (if y 7 = x then 1 else 0) + (if y 8 = x then 1 else 0) +
      (if y 9 = x then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl
  rw [h, e]
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  ring

/-- pairs of entries of a list of ten = pairs of different places -/
theorem pairs_ofFn (ls : Fin 10 → ℕ) (F : ℕ → ℕ → Prop) :
    (∃ x y R, (List.ofFn ls).Perm (x :: y :: R) ∧ F x y) ↔ ∃ i j : Fin 10, i ≠ j ∧ F (ls i) (ls j) := by
  constructor
  · rintro ⟨x, y, R, hP, hF⟩
    have hx : x ∈ List.ofFn ls := hP.mem_iff.mpr (by simp)
    have hy : y ∈ List.ofFn ls := hP.mem_iff.mpr (by simp)
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' ls x).mp hx
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' ls y).mp hy
    by_cases hij : ls i = ls j
    · have hc := hP.count_eq (ls i)
      rw [count_ofFn10, List.count_cons_self, List.count_cons, hij] at hc
      simp only [beq_self_eq_true, if_true] at hc
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < _ by rw [hc]; omega)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact ⟨u, v, huv, by rw [hu, hv]; rw [hij] at hF; exact hF⟩
    · exact ⟨i, j, fun h => hij (h ▸ rfl), hF⟩
  · rintro ⟨i, j, hij, hF⟩
    have hi : ls i ∈ List.ofFn ls := (List.mem_ofFn' ls _).mpr ⟨i, rfl⟩
    have hj : ls j ∈ (List.ofFn ls).erase (ls i) := by
      by_cases he : ls j = ls i
      · rw [he, ← List.count_pos_iff, List.count_erase_self, count_ofFn10]
        have : ({i, j} : Finset (Fin 10)) ⊆ Finset.univ.filter (fun k => ls k = ls i) := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hk with rfl | rfl
          · rfl
          · exact he
        have h2 := Finset.card_le_card this
        rw [Finset.card_pair hij] at h2
        omega
      · exact (List.mem_erase_of_ne he).mpr ((List.mem_ofFn' ls _).mpr ⟨j, rfl⟩)
    exact ⟨ls i, ls j, _, (List.perm_cons_erase hi).trans ((List.perm_cons_erase hj).cons _), hF⟩

theorem dsOK_lt {n : ℕ} {ds : List ℕ} (hds : dsOK n ds = true) : ∀ d ∈ ds, d < n := by
  simp only [dsOK, Bool.and_eq_true, List.all_eq_true] at hds
  exact fun d hd => Nat.ble_eq.mp (hds.1 d hd)

/-- the search with the first class number restricted to `[lo, hi)`: only the classes in that range are used -/
theorem search_core {p g BM lo hi : ℕ} {lift : List ℕ → Bool} {ds : List ℕ} (hn0 : 0 < p / 2)
    (hn : p / 2 < 255) (hb : bmOK p g BM = true) (hcard : cardOK (p / 2) BM = true) (hds : dsOK (p / 2) ds = true)
    (hc : ∀ k, lo ≤ k → k < hi → ∀ hk : k < ds.length, ClsOK (p / 2) BM lift (ds.take k) ds[k])
    (P : List ℕ → Prop)
    (hperm : ∀ l l' : List ℕ, l.Perm l' → P l → P l')
    (hshift : ∀ c l, P (l.map fun i => (i + c) % (p / 2)) → P l)
    (htime : ∀ t l, t < p / 2 → (∀ i ∈ l, p ≤ 11 * (g ^ ((i + t) % (p / 2)) % p) ∧
      11 * (g ^ ((i + t) % (p / 2)) % p) ≤ 10 * p) → P l)
    (hlift : ∀ l, l.length = 10 → (∀ i ∈ l, i < p / 2) → lift l = true → P l)
    (l : List ℕ) (hlen : l.length = 10) (hl : ∀ i ∈ l, i < p / 2) (hF : First (p / 2) ds lo hi l) : P l := by
  set n := p / 2 with hndef
  have hβ := cardOK_spec hn hcard
  by_cases hgood : ∃ t < n, ∀ i ∈ l, p ≤ 11 * (g ^ ((i + t) % n) % p) ∧ 11 * (g ^ ((i + t) % n) % p) ≤ 10 * p
  · obtain ⟨t, ht, h⟩ := hgood
    exact htime t l ht h
  have hbad : ∀ t < n, ∃ i ∈ l, bitAt BM ((i + t) % n) = true := by
    intro t ht
    by_contra hcon
    refine hgood ⟨t, ht, fun i hi => ?_⟩
    have h1 := List.all_eq_true.mp hb ((i + t) % n) (List.mem_range.mpr (Nat.mod_lt _ hn0))
    rw [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h1
    rcases h1 with h1 | h1
    · exact absurd ⟨i, hi, h1⟩ hcon
    · exact h1
  simp only [dsOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true, Nat.beq_eq] at hds
  obtain ⟨hdn, hdall⟩ := hds
  have hdn' : ∀ d ∈ ds, d < n := fun d hd => Nat.ble_eq.mp (hdn d hd)
  -- a translate of `l` contains `0` and the `k`-th difference
  let Q : ℕ → Prop := fun k => ∃ hk : k < ds.length, ∃ c M, (l.map fun i => (i + c) % n).Perm (0 :: ds[k] :: M)
  have pair : ∀ c x y M, (l.map fun i => (i + c) % n).Perm (x :: y :: M) → ∀ k, ∀ hk : k < ds.length,
      (y + n - x) % n = ds[k] ∨ (y + n - x) % n = (n - ds[k]) % n → Q k := by
    intro c x y M h k hk hor
    have hmem : ∀ z ∈ x :: y :: M, z < n := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp (h.mem_iff.mpr hz)
      exact Nat.mod_lt _ hn0
    have hx := hmem x (by simp)
    have hy := hmem y (by simp)
    have hdk := hdn' _ (List.getElem_mem hk)
    have main : ∀ x y, x < n → y < n → (l.map fun i => (i + c) % n).Perm (x :: y :: M) → (y + n - x) % n = ds[k] → Q k := by
      intro x y hx hy h he
      refine ⟨hk, c + (n - x), M.map fun i => (i + (n - x)) % n, ?_⟩
      have h1 := h.map fun i => (i + (n - x)) % n
      rw [List.map_map] at h1
      have e : ((fun i => (i + (n - x)) % n) ∘ fun i => (i + c) % n) = fun i => (i + (c + (n - x))) % n := by
        funext i; exact shift_shift n i c (n - x)
      rw [e, List.map_cons, List.map_cons, show x + (n - x) = n by omega, Nat.mod_self,
        show y + (n - x) = y + n - x by omega, he] at h1
      exact h1
    rcases hor with he | he
    · exact main x y hx hy h he
    · refine main y x hy hx (h.trans (List.Perm.swap y x M)) ?_
      have := flip_mod (n := n) hy hx
      have h2 := flip_mod (n := n) hx hy
      rw [← h2, he]
      rcases Nat.eq_zero_or_pos ds[k] with h0 | h0
      · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (show n - ds[k] < n by omega), show n - (n - ds[k]) = ds[k] by omega, Nat.mod_eq_of_lt hdk]
  have e0 : (l.map fun i => (i + 0) % n) = l := by
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun i hi => by rw [Nat.add_zero, Nat.mod_eq_of_lt (hl i hi)]; rfl
  have hex : ∃ k, Q k := by
    obtain ⟨x, y, M, hlM⟩ : ∃ x y M, l = x :: y :: M := by
      match l, hlen with
      | x :: y :: M, _ => exact ⟨x, y, M, rfl⟩
    obtain ⟨d, hd, hor⟩ := hdall ((y + n - x) % n) (Nat.mod_lt _ hn0)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    exact ⟨k, pair 0 x y M (by rw [e0, hlM]) k hk hor⟩
  -- a pair of `l` with the difference `ds[k]` gives `Q k`
  have hPQ : ∀ k (hk : k < ds.length), PairL n l ds[k] → Q k := by
    rintro k hk ⟨x, y, R, hR, he⟩
    have hx := hl x (hR.mem_iff.mpr (by simp))
    have hy := hl y (hR.mem_iff.mpr (by simp))
    exact pair 0 x y R (by rw [e0]; exact hR) k hk
      (Or.inl ((diff_iff hx hy (hdn' _ (List.getElem_mem hk))).mpr he))
  classical
  obtain ⟨hk, c, M, hM⟩ := Nat.find_spec hex
  have hmin := fun k' (h : k' < Nat.find hex) => Nat.find_min hex h
  set k := Nat.find hex with hkdef
  have hdk := hdn' _ (List.getElem_mem hk)
  obtain ⟨hlok, hkhi⟩ := hF k hk
    (by
      have h1 := pairL_of_translate hn0 hl hM hn0
      rwa [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hdk, ← List.getD_eq_getElem _ 0 hk] at h1)
    (fun k' hk' hP => hmin k' hk' (hPQ k' (by omega) (by rwa [List.getD_eq_getElem _ _ (by omega)] at hP)))
  have hMn : ∀ z ∈ 0 :: ds[k] :: M, z < n := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hM.mem_iff.mpr hz)
    exact Nat.mod_lt _ hn0
  obtain ⟨L, hL, hlL⟩ := hc k hlok hkhi hk M
    (by have := hM.length_eq; rw [List.length_map, hlen] at this; simp only [List.length_cons] at this; omega)
    (fun y hy => hMn y (by simp [hy]))
    (by
      intro j hj
      obtain ⟨i, hi, hb⟩ := hbad ((c + (n - j)) % n) (Nat.mod_lt _ hn0)
      refine ⟨(i + c) % n, hM.mem_iff.mp (List.mem_map.mpr ⟨i, hi, rfl⟩), ?_⟩
      rw [show (i + c) % n + n - j = (i + c) % n + (n - j) by omega, shift_shift]
      rwa [Nat.add_mod_mod] at hb)
    (by
      intro x y R hR
      by_contra hcon
      rw [Bool.not_eq_false, forb_bit] at hcon
      obtain ⟨d, hd, hor⟩ := hcon
      obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hd
      rw [List.length_take] at hk'
      rw [List.getElem_take] at hor
      exact hmin k' (by omega) (pair c x y R (hM.trans hR) k' (by omega) hor))
  apply hshift c
  refine hperm L _ (hL.trans ((List.Perm.swap 0 ds[k] M).trans hM.symm)) (hlift L ?_ ?_ hlL)
  · have := hM.length_eq
    rw [List.length_map, hlen] at this
    rw [hL.length_eq]; simpa using this.symm
  · intro i hi
    refine hMn i ?_
    have := hL.mem_iff.mp hi
    simp only [List.mem_cons] at this ⊢
    tauto

/-! #### From residues to logarithms -/

theorem fold_eq_iff {p : ℕ} (hp : 0 < p) (u v : ℕ) :
    fold p u = fold p v ↔ u % p = v % p ∨ (u + v) % p = 0 := by
  have a1 := Nat.mod_lt u hp
  have a2 := Nat.mod_lt v hp
  unfold fold
  rw [Nat.add_mod]
  generalize u % p = a at *
  generalize v % p = b at *
  rcases Nat.lt_or_ge (a + b) p with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

theorem fold_fold {p : ℕ} (hp : 0 < p) (z : ℕ) : fold p (fold p z) = fold p z := by
  have := Nat.mod_lt z hp
  unfold fold
  rw [Nat.mod_eq_of_lt (show min (z % p) (p - z % p) < p by omega)]
  omega

theorem fold_le (p z : ℕ) : fold p z ≤ p / 2 := by unfold fold; omega

/-- what `genOK` gives: `g ^ (p / 2) = ±1`, and `i ↦ fold p (g ^ i)` is a bijection from `[0, p/2)` onto `[1, p/2]` -/
theorem gen_facts {p g : ℕ} (hp : p.Prime) (hg : genOK p g = true) :
    fold p (g ^ (p / 2)) = 1 ∧ (∀ i, i < p / 2 → 1 ≤ fold p (g ^ i % p)) ∧
    (∀ r, 1 ≤ r → r ≤ p / 2 → ∃ i < p / 2, fold p (g ^ i % p) = r) ∧
    (∀ i j, i < p / 2 → j < p / 2 → fold p (g ^ i % p) = fold p (g ^ j % p) → i = j) := by
  have hpos := hp.pos
  rw [genOK, Bool.and_eq_true] at hg
  obtain ⟨hmask, hper'⟩ := hg
  have hper : fold p (g ^ (p / 2)) = 1 := by rw [← fold_mod]; exact Nat.eq_of_beq_eq_true hper'
  have hsurj : ∀ r < p / 2, ∃ i < p / 2, fold p (g ^ i % p) - 1 = r := by
    intro r hr
    apply genMask_spec
    rw [Nat.eq_of_beq_eq_true hmask]
    change (2 ^ (p / 2) - 1).testBit r = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hr
  have hne : ∀ i, i < p / 2 → 1 ≤ fold p (g ^ i % p) := by
    intro i hi
    by_contra h0
    have h0 : fold p (g ^ i % p) = 0 := by omega
    have h1 : fold p (g ^ (p / 2)) = 0 := by
      have hz : g ^ i % p = 0 := by
        have := Nat.mod_lt (g ^ i) hpos
        unfold fold at h0; rw [Nat.mod_mod] at h0; omega
      have hd : p ∣ g ^ (p / 2) :=
        dvd_trans (Nat.dvd_of_mod_eq_zero hz) (pow_dvd_pow g hi.le)
      unfold fold; rw [Nat.mod_eq_zero_of_dvd hd]; simp
    omega
  refine ⟨hper, hne, ?_, ?_⟩
  · intro r h1 h2
    obtain ⟨i, hi, e⟩ := hsurj (r - 1) (by omega)
    exact ⟨i, hi, by have := hne i hi; omega⟩
  · intro i j hi hj he
    let f : Fin (p / 2) → Fin (p / 2) := fun x => ⟨fold p (g ^ x.1 % p) - 1, by
      have := fold_le p (g ^ x.1 % p); have := hne x.1 x.2; omega⟩
    have hs : Function.Surjective f := by
      intro r
      obtain ⟨x, hx, e⟩ := hsurj r.1 r.2
      exact ⟨⟨x, hx⟩, Fin.ext e⟩
    have hinj := Finite.injective_iff_surjective.mpr hs
    have h2 := @hinj ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ext (by
      show fold p (g ^ i % p) - 1 = fold p (g ^ j % p) - 1
      rw [he]))
    exact congrArg Fin.val h2

/-- two residues `±g ^ u`, `±g ^ v` have the ratio `±g ^ d` iff `v = u + d` mod `p / 2` -/
theorem ratio_iff {p g : ℕ} (hp : p.Prime) (h11 : 11 < p) (hg : genOK p g = true) {u v : ℕ}
    (hv : v < p / 2) (d : ℕ) :
    (fold p (g ^ v % p) % p = g ^ d * fold p (g ^ u % p) % p ∨
      (fold p (g ^ v % p) + g ^ d * fold p (g ^ u % p)) % p = 0) ↔ (u + d) % (p / 2) = v := by
  obtain ⟨hper, -, -, hinj⟩ := gen_facts hp hg
  have hpos := hp.pos
  have h3 : 3 < p := by omega
  have hn0 : 0 < p / 2 := by omega
  rw [← fold_eq_iff hpos, fold_fold hpos, fold_mul_fold hpos, fold_congr (Nat.mul_mod_mod _ _ _), ← pow_add,
    ← fold_pow_mod h3 hper, ← fold_mod p (g ^ ((d + u) % (p / 2))), add_comm d u]
  constructor
  · intro h
    exact (hinj v _ hv (Nat.mod_lt _ hn0) h).symm
  · intro h
    rw [h]

/-- logarithms of a pattern of residues in `[1, p/2]` -/
theorem logs_exist {p g : ℕ} (hp : p.Prime) (hg : genOK p g = true) (a : Fin 10 → ℕ)
    (ha : ∀ i, 1 ≤ a i ∧ a i ≤ p / 2) :
    ∃ ls : Fin 10 → ℕ, (∀ i, ls i < p / 2) ∧ ∀ i, fold p (g ^ ls i % p) = a i := by
  obtain ⟨-, -, hex, -⟩ := gen_facts hp hg
  choose ls hls1 hls2 using fun i => hex (a i) (ha i).1 (ha i).2
  exact ⟨ls, hls1, hls2⟩

/-- a pair of logarithms with the difference `d` = a pair of residues with the ratio `±g ^ d` -/
theorem pairL_iff {p g : ℕ} (hp : p.Prime) (h11 : 11 < p) (hg : genOK p g = true) (ls : Fin 10 → ℕ)
    (hls : ∀ i, ls i < p / 2) (a : Fin 10 → ℕ) (hfold : ∀ i, fold p (g ^ ls i % p) = a i) (d : ℕ) :
    PairL (p / 2) (List.ofFn ls) d ↔
      ∃ i j : Fin 10, i ≠ j ∧ (a j % p = g ^ d * a i % p ∨ (a j + g ^ d * a i) % p = 0) := by
  refine (pairs_ofFn ls fun x y => (x + d) % (p / 2) = y).trans ?_
  refine exists_congr fun i => exists_congr fun j => and_congr_right fun _ => ?_
  rw [← hfold i, ← hfold j]
  exact (ratio_iff hp h11 hg (u := ls i) (hls j) d).symm

/-- the residue form of a search result for the logarithm lists with a property `F` -/
theorem cls_core {p g : ℕ} (hp : p.Prime) (h11 : 11 < p) (hg : genOK p g = true)
    {lift : List ℕ → Bool} (hB : LogLiftSpec p g lift) (F : List ℕ → Prop)
    (hS : ∀ P : List ℕ → Prop, (∀ l l' : List ℕ, l.Perm l' → P l → P l') →
      (∀ c l, P (l.map fun i => (i + c) % (p / 2)) → P l) →
      (∀ t l, t < p / 2 → (∀ i ∈ l, p ≤ 11 * (g ^ ((i + t) % (p / 2)) % p) ∧
        11 * (g ^ ((i + t) % (p / 2)) % p) ≤ 10 * p) → P l) →
      (∀ l, l.length = 10 → (∀ i ∈ l, i < p / 2) → lift l = true → P l) →
      ∀ l : List ℕ, l.length = 10 → (∀ i ∈ l, i < p / 2) → F l → P l)
    (a : Fin 10 → ℕ) (h0 : a 0 = 1) (hmono : Monotone a) (h9 : a 9 ≤ p / 2)
    (hF : ∀ ls : Fin 10 → ℕ, (∀ i, ls i < p / 2) → (∀ i, fold p (g ^ ls i % p) = a i) → F (List.ofFn ls))
    (y : Fin 10 → ℕ) (hy : ∀ i : Fin 10, y i % p = a i)
    (c1 : 1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card)
    (c2 : (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8)
    (c3 : 1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card)
    (c4 : (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4) :
    ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p := by
  have h3 : 3 < p := by omega
  have hpos := hp.pos
  obtain ⟨hper, -, -, -⟩ := gen_facts hp hg
  have hr : ∀ i, 1 ≤ a i ∧ a i ≤ p / 2 := fun i =>
    ⟨h0 ▸ hmono (Fin.zero_le i), (hmono (Fin.le_last i)).trans h9⟩
  obtain ⟨ls, hls, hfold⟩ := logs_exist hp hg a hr
  let res : ℕ → ℕ := fun i => g ^ i % p
  have hshift : ∀ i c, fold p (res ((i + c) % (p / 2))) = fold p (g ^ c * fold p (res i)) := by
    intro i c
    simp only [res]
    rw [fold_mod, fold_pow_mod h3 hper, fold_mul_fold hpos, pow_add, mul_comm (g ^ c)]
    exact fold_mul_congr hpos (fold_mod p _).symm rfl
  have main := hS (fun l => Lifts p (l.map fun i => fold p (res i)))
    (fun l l' h hl => Lifts.perm _ _ (h.map _) hl)
    (fun c l hl => by
      apply Lifts.scale hp h11 (g ^ c)
      rw [List.map_map] at hl ⊢
      have e : ((fun i => fold p (res i)) ∘ fun i => (i + c) % (p / 2)) =
          ((fun r => fold p (g ^ c * r)) ∘ fun i => fold p (res i)) := by
        funext i; exact hshift i c
      rwa [e] at hl)
    (fun t l _ hl => by
      apply Lifts.time hpos (g ^ t)
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      have hgd : good p 1 (g ^ ((i + t) % (p / 2)) % p) := by
        unfold good; rw [Nat.one_mul, Nat.mod_mod]; exact hl i hi
      refine (good_iff hpos ?_).mp hgd
      rw [one_mul]
      exact (hshift i t).trans (by rw [fold_mul_fold hpos]))
    (fun l h1 h2 h ys hys ha => by
      obtain ⟨zs, za, zb, zd⟩ := signs hpos (l.map res) ys
        (by intro r hr; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr; exact Nat.mod_lt _ hpos)
        (by rw [hys, List.map_map]; rfl)
      apply zd
      exact hB l h1 h2 h zs za (ha.congr zb))
    (List.ofFn ls) (by simp)
    (by intro i hi; obtain ⟨j, rfl⟩ := (List.mem_ofFn' ls i).mp hi; exact hls j) (hF ls hls hfold)
  have e : (List.ofFn ls).map (fun i => fold p (res i)) = List.ofFn a := by
    rw [List.map_ofFn]; congr 1; funext i; exact hfold i
  rw [e] at main
  obtain ⟨s, hs⟩ := main (List.ofFn y)
    (by
      rw [List.map_ofFn]
      congr 1
      funext i
      simp only [Function.comp, fold, hy i]
      have := hr i
      omega)
    (by unfold Allowed; simp only [card_filter_ofFn]; exact ⟨c1, c2, c3, c4⟩)
  exact ⟨s, fun i => hs (y i) ((List.mem_ofFn' y (y i)).mpr ⟨i, rfl⟩)⟩

/-! #### The restricted statements (core and Mathlib notions only) -/

/-- the sieve at `p` for the patterns whose first ratio class, in the order `D`, is below `hi` but not below `lo`:
some pair of residues has ratio `± g ^ D[k]` with `k < hi`, and no pair has such a ratio with `k < lo` -/
def ClsCase (p g : ℕ) (D : List ℕ) (lo hi : ℕ) : Prop :=
  ∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 →
    (∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < hi ∧
      (a j % p = g ^ D.getD k 0 * a i % p ∨ (a j + g ^ D.getD k 0 * a i) % p = 0)) →
    (∀ i j : Fin 10, i ≠ j → ∀ k, k < lo →
      ¬ (a j % p = g ^ D.getD k 0 * a i % p ∨ (a j + g ^ D.getD k 0 * a i) % p = 0)) →
    ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p

/-- the same for the last range: no ratio class below `lo` (no upper condition) -/
def ClsTail (p g : ℕ) (D : List ℕ) (lo : ℕ) : Prop :=
  ∀ a : Fin 10 → ℕ, a 0 = 1 → Monotone a → a 9 ≤ p / 2 →
    (∀ i j : Fin 10, i ≠ j → ∀ k, k < lo →
      ¬ (a j % p = g ^ D.getD k 0 * a i % p ∨ (a j + g ^ D.getD k 0 * a i) % p = 0)) →
    ∀ y : Fin 10 → ℕ, (∀ i : Fin 10, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 2 ∣ y i)).card ≤ 8 →
      1 ≤ (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 10 => 11 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 10, 2 * p ≤ (s * y i) % (22 * p) ∧ (s * y i) % (22 * p) ≤ 20 * p

/-- the search over the classes `lo ≤ k < hi` proves the sieve for the patterns whose first class is there -/
theorem clsCase_of_blocks {p g BM lo hi : ℕ} {lift : List ℕ → Bool} {D : List ℕ} (ms : List (ℕ × List ℕ))
    (hp : p.Prime) (h11 : 11 < p) (hg : genOK p g = true) (hn0 : 0 < p / 2) (hn : p / 2 < 255)
    (hb : bmOK p g BM = true) (hcard : cardOK (p / 2) BM = true) (hds : dsOK (p / 2) D = true)
    (hB : LogLiftSpec p g lift) (hc : BlocksTo (p / 2) BM lift D hi lo ms) : ClsCase p g D lo hi := by
  have hβ := cardOK_spec hn hcard
  have hdn := dsOK_lt hds
  intro a h0 hmono h9 hhi hlo
  refine cls_core hp h11 hg hB (First (p / 2) D lo hi)
    (fun P h1 h2 h3 h4 => search_core hn0 hn hb hcard hds
      (fun k hk1 hk2 hk => BlocksTo.get hn0 hn hβ hdn ms lo hc k hk1 hk2 hk) P h1 h2 h3 h4) a h0 hmono h9 ?_
  intro ls hls hfold k hk hP hmin
  have hPL := pairL_iff hp h11 hg ls hls a hfold
  constructor
  · by_contra h
    obtain ⟨i, j, hij, hr⟩ := (hPL _).mp hP
    exact hlo i j hij k (by omega) hr
  · by_contra h
    obtain ⟨i, j, hij, k0, hk0, hr⟩ := hhi
    exact hmin k0 (by omega) ((hPL _).mpr ⟨i, j, hij, hr⟩)

/-- the search from class `lo` to the end proves the sieve for the patterns with no ratio class below `lo` -/
theorem clsTail_of_blocks {p g BM lo : ℕ} {lift : List ℕ → Bool} {D : List ℕ} (ms : List (ℕ × List ℕ))
    (hp : p.Prime) (h11 : 11 < p) (hg : genOK p g = true) (hn0 : 0 < p / 2) (hn : p / 2 < 255)
    (hb : bmOK p g BM = true) (hcard : cardOK (p / 2) BM = true) (hds : dsOK (p / 2) D = true)
    (hB : LogLiftSpec p g lift) (hc : Blocks (p / 2) BM lift D lo ms) : ClsTail p g D lo := by
  have hβ := cardOK_spec hn hcard
  have hdn := dsOK_lt hds
  intro a h0 hmono h9 hlo
  refine cls_core hp h11 hg hB (First (p / 2) D lo D.length)
    (fun P h1 h2 h3 h4 => search_core hn0 hn hb hcard hds
      (fun k hk1 _ hk => Blocks.get hn0 hn hβ hdn ms lo hc k hk1 hk) P h1 h2 h3 h4) a h0 hmono h9 ?_
  intro ls hls hfold k hk hP hmin
  refine ⟨?_, hk⟩
  by_contra h
  obtain ⟨i, j, hij, hr⟩ := (pairL_iff hp h11 hg ls hls a hfold _).mp hP
  exact hlo i j hij k (by omega) hr

/-- with `lo = 0` the tail statement is the whole sieve statement -/
theorem primeCase_of_tail {p g : ℕ} {D : List ℕ} (h : ClsTail p g D 0) : PrimeCase p :=
  fun a h0 hmono h9 => h a h0 hmono h9 fun _ _ _ _ hk => absurd hk (Nat.not_lt_zero _)

/-- gluing: a range `[lo, mid)` and the tail from `mid` give the tail from `lo` -/
theorem clsTail_glue {p g : ℕ} {D : List ℕ} {lo mid : ℕ} (h1 : ClsCase p g D lo mid) (h2 : ClsTail p g D mid) :
    ClsTail p g D lo := by
  intro a h0 hmono h9 hlo
  by_cases hc : ∃ i j : Fin 10, i ≠ j ∧ ∃ k, k < mid ∧
      (a j % p = g ^ D.getD k 0 * a i % p ∨ (a j + g ^ D.getD k 0 * a i) % p = 0)
  · exact h1 a h0 hmono h9 hc hlo
  · refine h2 a h0 hmono h9 fun i j hij k hk hr => hc ⟨i, j, hij, k, hk, hr⟩




/-! ### Class statements only read the order list below their bound -/

theorem clsCase_congr {p g lo hi : ℕ} {D E : List ℕ} (hlo : lo ≤ hi) (hE : ∀ k < hi, E.getD k 0 = D.getD k 0)
    (h : ClsCase p g D lo hi) : ClsCase p g E lo hi := by
  intro a h0 hmono h9 hex hno
  refine h a h0 hmono h9 ?_ ?_
  · obtain ⟨i, j, hij, k, hk, hr⟩ := hex
    exact ⟨i, j, hij, k, hk, by rw [← hE k hk]; exact hr⟩
  · intro i j hij k hk hr
    exact hno i j hij k hk (by rw [hE k (by omega)]; exact hr)

theorem clsTail_congr {p g lo : ℕ} {D E : List ℕ} (hE : ∀ k < lo, E.getD k 0 = D.getD k 0)
    (h : ClsTail p g D lo) : ClsTail p g E lo := by
  intro a h0 hmono h9 hno
  refine h a h0 hmono h9 ?_
  intro i j hij k hk hr
  exact hno i j hij k hk (by rw [hE k hk]; exact hr)



/-! ### Cover certificates: a hard case with one speed `≡ 11` up to sign, that speed divisible by 11

`nine_win` settles the speed lists whose speed of small residue `11` is not divisible by 11. For the rest, the digits mod
11 are normalized by a unit (the first nonzero digit becomes `1`), and a digit cover (`LRCover.Covered`) names a time
`tmC p sh c` that works for the normalized speeds; the kill masks are checked against their definition (`killOK`). -/

namespace L11

/-- candidate `c < 121` of the shift family `sh`: the time `2p (c / 11) + sh + c % 11 + 1` -/
def tmC (p sh c : ℕ) : ℕ := 2 * p * (c / 11) + sh + c % 11 + 1

/-- the speed mod `22p` with residue `μ` mod `2p` and `d` mod 11 (`a`, `b`: the idempotents of `2p` and 11) -/
def yAB (a b μ d : ℕ) : ℕ := a * μ + b * d

/-- every candidate that the masks leave alive puts the speed `yAB a b μs[i] d` in the window -/
def killOK (p sh a b : ℕ) (μs : List ℕ) (K : List (List ℕ)) : Bool :=
  (List.range 10).all fun i => (List.range 11).all fun d => (List.range 121).all fun c =>
    ((K.getD i []).getD d 0).testBit (8 * c) ||
      (Nat.ble (2 * p) (tmC p sh c * yAB a b (μs.getD i 0) d % (22 * p)) &&
        Nat.ble (tmC p sh c * yAB a b (μs.getD i 0) d % (22 * p)) (20 * p))

theorem killOK_spec {p sh a b : ℕ} {μs : List ℕ} {K : List (List ℕ)} (h : killOK p sh a b μs K = true)
    {i d c : ℕ} (hi : i < 10) (hd : d < 11) (hc : c < 121)
    (hbit : ((K.getD i []).getD d 0).testBit (8 * c) = false) :
    2 * p ≤ tmC p sh c * yAB a b (μs.getD i 0) d % (22 * p) ∧
      tmC p sh c * yAB a b (μs.getD i 0) d % (22 * p) ≤ 20 * p := by
  unfold killOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h i hi d hd c hc with h1 | h1
  · rw [hbit] at h1; exact absurd h1 Bool.false_ne_true
  · exact h1

/-- the number of zero digits of ten digits read off a list -/
theorem zc_list (ys : List ℕ) (hl : ys.length = 10) (ev : Fin 10 → ℕ)
    (hev : ∀ i : Fin 10, ev i = 0 ↔ ys.getD i 0 % 11 = 0) :
    LRCover.zc ev = ys.countP (11 ∣ ·) := by
  match ys, hl with
  | [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9], _ =>
    unfold LRCover.zc
    rw [Finset.card_filter]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hev, List.countP_cons, List.countP_nil,
      Nat.dvd_iff_mod_eq_zero, decide_eq_true_eq]
    simp
    omega

/-- the unit step: a nonzero digit mod 11 times anything is zero only for zero -/
theorem unit11 {u y : ℕ} (hu : u % 11 ≠ 0) : u * y % 11 = 0 ↔ y % 11 = 0 := by
  have key : ∀ x < 11, ∀ z < 11, x ≠ 0 → (x * z % 11 = 0 ↔ z = 0) := by decide
  rw [Nat.mul_mod]
  exact key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) hu

/-- A digit-cover certificate settles the speed lists with parity code `v` of the hard list `L`: the speeds are, up to
sign and the unit `w`, the small numbers `ks` (`smallOK`), `ks[j]` is the only multiple of 11, and `Covered` covers the
normalized digit vectors whose digit `j` is zero (allowed digits `A`, kill masks `K`, shift family `sh`). -/
theorem cover_LLv {p g a b sh w j v : ℕ} {L ks : List ℕ} {K A : List (List ℕ)}
    (hp : p.Prime) (h11 : 11 < p) (hw : Nat.Coprime w (2 * p))
    (ha1 : a % (2 * p) = 1) (ha0 : a % 11 = 0) (hb0 : b % (2 * p) = 0) (hb1 : b % 11 = 1)
    (hs : smallOK p w (muA p g L v) ks = true) (hks : ∀ i < 10, ks.getD i 0 % 11 = 0 → i = j)
    (hA : ∀ i < 10, ∀ d < 11, (i = j → d = 0) → d ∈ A.getD i [])
    (hk : killOK p sh a b (muA p g L v) K = true) (hc : LRCover.Covered 121 K A 1 4 true) :
    LLv p g L v := by
  intro ys hys ha hv
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have e := muA_eq hp.pos hp2 ys L hys
  rw [hv] at e
  obtain ⟨μs, hμs⟩ : ∃ μs, μs = muA p g L v := ⟨_, rfl⟩
  rw [← hμs] at e hs hk
  have hsm := hs
  unfold smallOK at hsm
  simp only [Bool.and_eq_true, beq_iff_eq] at hsm
  obtain ⟨⟨⟨hl1, hl2⟩, -⟩, -⟩ := hsm
  have hlen : ys.length = 10 := by
    have := congrArg List.length e
    rw [List.length_map] at this
    omega
  have hres : ∀ i < 10, ys.getD i 0 % (2 * p) = μs.getD i 0 := by
    intro i hi
    rw [← e, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  by_cases hy : ys.getD j 0 % 11 = 0
  · -- the cover
    have hex : ∃ k, k < 10 ∧ ys.getD k 0 % 11 ≠ 0 := by
      by_contra hno
      push_neg at hno
      have hall : ys.countP (11 ∣ ·) = ys.length := by
        rw [List.countP_eq_length]
        intro y hy'
        obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hy'
        have := hno k (by omega)
        rw [List.getD_eq_getElem _ _ hk'] at this
        simpa [Nat.dvd_iff_mod_eq_zero] using this
      have := ha.2.2.2
      omega
    classical
    obtain ⟨hj0, hnz⟩ := Nat.find_spec hex
    have hmin : ∀ k < Nat.find hex, ys.getD k 0 % 11 = 0 := by
      intro k hk'
      have := Nat.find_min hex hk'
      push_neg at this
      exact this (by omega)
    obtain ⟨j0, hj0e⟩ : ∃ j0, j0 = Nat.find hex := ⟨_, rfl⟩
    rw [← hj0e] at hj0 hnz hmin
    obtain ⟨u, hu⟩ : ∃ u, u = (ys.getD j0 0 % 11) ^ 9 % 11 := ⟨_, rfl⟩
    have hu1 : u * ys.getD j0 0 % 11 = 1 := by
      have key : ∀ x < 11, x ≠ 0 → x ^ 9 % 11 * x % 11 = 1 := by decide
      rw [Nat.mul_mod, hu, Nat.mod_mod]
      exact key _ (Nat.mod_lt _ (by norm_num)) hnz
    have hu0 : u % 11 ≠ 0 := by
      intro h
      rw [Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod] at hu1
      exact absurd hu1 (by norm_num)
    obtain ⟨ev, hev⟩ : ∃ ev : Fin 10 → ℕ, ∀ i, ev i = u * ys.getD i 0 % 11 := ⟨_, fun _ => rfl⟩
    have hz : ∀ i : Fin 10, ev i = 0 ↔ ys.getD i 0 % 11 = 0 := fun i => by rw [hev]; exact unit11 hu0
    have hzc := zc_list ys hlen ev hz
    have hnorm : LRCover.Normalized ev := by
      intro i hpre
      rcases Nat.lt_trichotomy (i : ℕ) j0 with hlt | heq | hgt
      · rw [(hz i).mpr (hmin i hlt)]; omega
      · rw [hev, heq, hu1]
      · have := hpre ⟨j0, hj0⟩ (Fin.mk_lt_mk.mpr hgt)
        rw [hev] at this
        simp only at this
        rw [hu1] at this
        exact absurd this (by norm_num)
    have hAe : ∀ i : Fin 10, ev i ∈ A.getD i [] := by
      intro i
      refine hA i i.2 (ev i) (by rw [hev]; exact Nat.mod_lt _ (by norm_num)) ?_
      intro hij
      exact (hz i).mpr (by rw [hij]; exact hy)
    obtain ⟨c, hc121, hbits⟩ := hc ev hAe ⟨by rw [hzc]; exact ha.2.2.1, by rw [hzc]; exact ha.2.2.2⟩
      (fun _ => hnorm)
    have hcop : Nat.Coprime (2 * p) 11 :=
      Nat.Coprime.mul (by norm_num) ((Nat.coprime_primes hp (by norm_num)).mpr (by omega))
    refine ⟨tmC p sh c * (a + b * u), fun y hy' => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy'
    have hi10 : i < 10 := by omega
    have hwin := killOK_spec hk hi10 (by rw [hev]; exact Nat.mod_lt _ (by norm_num)) hc121
      (hbits ⟨i, hi10⟩)
    rw [hev] at hwin
    simp only at hwin
    -- the speed times the unit's lift agrees with `yAB` mod `2p` and mod 11
    have hY : ys.getD i 0 = ys[i] := List.getD_eq_getElem _ _ hi
    have hμ : μs.getD i 0 = ys[i] % (2 * p) := by rw [← hres i hi10, hY]
    have m1 : (a + b * u) * ys[i] ≡ yAB a b (μs.getD i 0) (u * ys.getD i 0 % 11) [MOD 2 * p] := by
      have h1 : a ≡ 1 [MOD 2 * p] := by
        unfold Nat.ModEq; rw [ha1, Nat.mod_eq_of_lt (by omega)]
      have h2 : b ≡ 0 [MOD 2 * p] := by
        unfold Nat.ModEq; rw [hb0, Nat.zero_mod]
      unfold yAB
      calc (a + b * u) * ys[i] ≡ (1 + 0 * u) * ys[i] [MOD 2 * p] := (h1.add (h2.mul_right u)).mul_right _
        _ = ys[i] := by ring
        _ ≡ ys[i] % (2 * p) [MOD 2 * p] := (Nat.mod_modEq _ _).symm
        _ = 1 * μs.getD i 0 + 0 * (u * ys.getD i 0 % 11) := by rw [hμ]; ring
        _ ≡ a * μs.getD i 0 + b * (u * ys.getD i 0 % 11) [MOD 2 * p] :=
          (h1.symm.mul_right _).add (h2.symm.mul_right _)
    have m2 : (a + b * u) * ys[i] ≡ yAB a b (μs.getD i 0) (u * ys.getD i 0 % 11) [MOD 11] := by
      have h3 : a ≡ 0 [MOD 11] := by
        unfold Nat.ModEq; rw [ha0, Nat.zero_mod]
      have h4 : b ≡ 1 [MOD 11] := by
        unfold Nat.ModEq; rw [hb1]
      unfold yAB
      calc (a + b * u) * ys[i] ≡ (0 + 1 * u) * ys[i] [MOD 11] := (h3.add (h4.mul_right u)).mul_right _
        _ = u * ys.getD i 0 := by rw [hY]; ring
        _ ≡ u * ys.getD i 0 % 11 [MOD 11] := (Nat.mod_modEq _ _).symm
        _ = 0 * μs.getD i 0 + 1 * (u * ys.getD i 0 % 11) := by ring
        _ ≡ a * μs.getD i 0 + b * (u * ys.getD i 0 % 11) [MOD 11] :=
          (h3.symm.mul_right _).add (h4.symm.mul_right _)
    have m := ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨m1, m2⟩).mul_left (tmC p sh c)
    unfold Nat.ModEq at m
    rw [show 2 * p * 11 = 22 * p by ring] at m
    rw [show tmC p sh c * (a + b * u) * ys[i] = tmC p sh c * ((a + b * u) * ys[i]) by ring, m]
    exact hwin
  · -- the speed of small residue 11 is not divisible by 11
    refine nine_win hp h11 hw (by rw [e]; exact hs) ?_
    intro y k hyk hk0
    obtain ⟨i, hi, hyi⟩ := List.getElem_of_mem hyk
    rw [List.getElem_zip] at hyi
    simp only [Prod.mk.injEq] at hyi
    obtain ⟨rfl, rfl⟩ := hyi
    have hi1 : i < ys.length := by simp at hi; omega
    have hi2 : i < ks.length := by simp at hi; omega
    have hij : i = j := hks i (by omega) (by rw [List.getD_eq_getElem _ _ hi2]; exact hk0)
    subst hij
    rw [List.getD_eq_getElem _ _ hi1] at hy
    exact hy

end L11



/-! ### Two-level slices: the first choice of a class fixed, the second choice in a window

A kernel check keeps every intermediate term until the declaration ends (about 15 KB per search node here), so a check
must stay small. `slice` cuts a class by windows of its first choice; `sliceX` cuts the subtree of one first choice `x`
by windows of the second choice. `WinsX` mixes both kinds of window in one class, `BlocksXTo` is `BlocksTo` with
`WinsX`, and `clsCase_of_blocksX`, `clsTail_of_blocksX` give the class statements as before. -/

/-- windows `[lo, w₁), [w₁, w₂), ...` that each pass the check `f`, the last bound at least `n` -/
def WinChain (f : ℕ → ℕ → Bool) (n : ℕ) : ℕ → List ℕ → Prop
  | lo, [] => n ≤ lo
  | lo, hi :: ws => f lo hi = true ∧ WinChain f n hi ws

theorem WinChain.mono {f g : ℕ → ℕ → Bool} {n : ℕ} (h : ∀ lo hi, f lo hi = true → g lo hi = true) :
    ∀ (ws : List ℕ) (lo : ℕ), WinChain f n lo ws → WinChain g n lo ws
  | [], _, hw => hw
  | hi :: ws, lo, hw => ⟨h lo hi hw.1, WinChain.mono h ws hi hw.2⟩

/-- the step with `r + 2` elements to choose, its first choice fixed to `x` (if `x` is in the branch set), the child
step's loop restricted to the window `[lo, hi)` of the child's branch set -/
def srchX (leaf : List Nat → Bool) (B2 G C R P O O1 s s7 r x lo hi U A : Nat) (acc : List Nat) : Bool :=
  if hvy B2 O s7 (r + 1) U A = 0 then true else
    if bitAt (bset B2 R P O O1 s s7 (r + 1) U A) (8 * x) = true then
      srchW leaf B2 G C R P O O1 s s7 r lo hi (U &&& ((G * 256 ^ x) >>> s))
        ((A ^^^ lowL (bset B2 R P O O1 s s7 (r + 1) U A) x) &&& ((C * 256 ^ x) >>> s)) (256 ^ x :: acc)
    else true

/-- the windows of one search state: every cover of exactly `r + 1` more elements reaches the leaf -/
theorem winsAt_spec {n : ℕ} (hn : n < 255) (β ν : ℕ → Bool)
    (hβ : ((Finset.range n).filter fun j => β j = true).card ≤ 127) (R2 : ℕ) (leaf : List ℕ → Bool) (r : ℕ)
    (U V : ℕ → Bool) (A M : List ℕ) (hA : ∀ i ∈ A, i < n) (ws : List ℕ)
    (hw : WinChain (fun lo hi => srchW leaf (enc (2 * n) fun k => β (k % n)) (per' n β) (enc (2 * n) fun k => ν (k % n))
        R2 (256 ^ n) (enc n (fun _ => true) * 256 ^ n) (enc n fun _ => true) (8 * n) (8 * n + 7) r lo hi (enc n U)
        (enc n V) (A.map fun i => 256 ^ i)) n 0 ws)
    (hlen : M.length = r + 1) (hMV : Sub n M V) (hcov : ∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true)
    (hν : ∀ x ∈ M, ∀ y ∈ M.erase x, ν ((y + n - x) % n) = true) :
    ∃ L : List ℕ, L.Perm (A ++ M) ∧ leaf (L.map fun i => 256 ^ i) = true := by
  obtain ⟨_, Sp, hS, _, y0, hy0, hSy0⟩ := bset_spec hn β hβ R2 r U V M hlen hMV hcov
  have key : ∀ (ws : List ℕ) (lo : ℕ),
      WinChain (fun lo hi => srchW leaf (enc (2 * n) fun k => β (k % n)) (per' n β) (enc (2 * n) fun k => ν (k % n))
        R2 (256 ^ n) (enc n (fun _ => true) * 256 ^ n) (enc n fun _ => true) (8 * n) (8 * n + 7) r lo hi (enc n U)
        (enc n V) (A.map fun i => 256 ^ i)) n lo ws →
      (∀ y ∈ M, (bset (enc (2 * n) fun k => β (k % n)) R2 (256 ^ n) (enc n (fun _ => true) * 256 ^ n)
        (enc n fun _ => true) (8 * n) (8 * n + 7) r (enc n U) (enc n V)).testBit (8 * y) = true → lo ≤ y) →
      ∃ L : List ℕ, L.Perm (A ++ M) ∧ leaf (L.map fun i => 256 ^ i) = true := by
    intro ws
    induction ws with
    | nil =>
      intro lo hw hlo
      have hw' : n ≤ lo := hw
      have := hlo y0 hy0 (by rw [hS, enc_bit _ (hMV y0 hy0).1]; exact hSy0)
      have := (hMV y0 hy0).1
      omega
    | cons hi ws ih =>
      intro lo hw hlo
      obtain ⟨hc, hw⟩ := hw
      by_cases hh : ∃ y ∈ M, (bset (enc (2 * n) fun k => β (k % n)) R2 (256 ^ n) (enc n (fun _ => true) * 256 ^ n)
          (enc n fun _ => true) (8 * n) (8 * n + 7) r (enc n U) (enc n V)).testBit (8 * y) = true ∧ y < hi
      · exact srchW_spec hn β ν hβ R2 leaf r lo hi U V A M hA hc hlen hMV hcov hν hlo hh
      · exact ih hi hw (fun y hy hs => by
          by_contra hlt
          exact hh ⟨y, hy, hs, by omega⟩)
  exact key ws 0 hw (fun _ _ _ => Nat.zero_le _)

/-- the first choice `x` (the least element of the cover in the branch set) with the windows of the second choice -/
theorem srchX_spec {n : ℕ} (hn : n < 255) (β ν : ℕ → Bool)
    (hβ : ((Finset.range n).filter fun j => β j = true).card ≤ 127) (R2 : ℕ) (leaf : List ℕ → Bool) (r x : ℕ)
    (U V : ℕ → Bool) (A M : List ℕ) (hA : ∀ i ∈ A, i < n) (ws : List ℕ)
    (hw : WinChain (fun lo hi => srchX leaf (enc (2 * n) fun k => β (k % n)) (per' n β) (enc (2 * n) fun k => ν (k % n))
        R2 (256 ^ n) (enc n (fun _ => true) * 256 ^ n) (enc n fun _ => true) (8 * n) (8 * n + 7) r x lo hi (enc n U)
        (enc n V) (A.map fun i => 256 ^ i)) n 0 ws)
    (hlen : M.length = r + 2) (hMV : Sub n M V) (hcov : ∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true)
    (hν : ∀ x ∈ M, ∀ y ∈ M.erase x, ν ((y + n - x) % n) = true)
    (hlo : ∀ y ∈ M, (bset (enc (2 * n) fun k => β (k % n)) R2 (256 ^ n) (enc n (fun _ => true) * 256 ^ n)
        (enc n fun _ => true) (8 * n) (8 * n + 7) (r + 1) (enc n U) (enc n V)).testBit (8 * y) = true → x ≤ y)
    (hx : x ∈ M) (hSx : (bset (enc (2 * n) fun k => β (k % n)) R2 (256 ^ n) (enc n (fun _ => true) * 256 ^ n)
        (enc n fun _ => true) (8 * n) (8 * n + 7) (r + 1) (enc n U) (enc n V)).testBit (8 * x) = true) :
    ∃ L : List ℕ, L.Perm (A ++ M) ∧ leaf (L.map fun i => 256 ^ i) = true := by
  obtain ⟨hH, Sp, hS, hSV, _⟩ := bset_spec hn β hβ R2 (r + 1) U V M hlen hMV hcov
  have hxn := (hMV x hx).1
  rw [hS] at hlo hSx
  rw [enc_bit _ hxn] at hSx
  -- every window is the child's window
  have hchild : ∀ lo hi, srchX leaf (enc (2 * n) fun k => β (k % n)) (per' n β) (enc (2 * n) fun k => ν (k % n))
        R2 (256 ^ n) (enc n (fun _ => true) * 256 ^ n) (enc n fun _ => true) (8 * n) (8 * n + 7) r x lo hi (enc n U)
        (enc n V) (A.map fun i => 256 ^ i) =
      srchW leaf (enc (2 * n) fun k => β (k % n)) (per' n β) (enc (2 * n) fun k => ν (k % n))
        R2 (256 ^ n) (enc n (fun _ => true) * 256 ^ n) (enc n fun _ => true) (8 * n) (8 * n + 7) r lo hi
        (enc n fun j => U j && !β ((x + n - j) % n))
        (enc n fun j => (V j ^^ (Sp j && decide (j < x))) && ν ((j + n - x) % n)) ((x :: A).map fun i => 256 ^ i) := by
    intro lo hi
    unfold srchX
    rw [if_neg hH, hS, bitAt_eq, enc_bit _ hxn, if_pos hSx, lowL_enc, enc_xor, row' β U hxn, row ν _ hxn]
    rfl
  obtain ⟨L, hL, hl'⟩ := winsAt_spec hn β ν hβ R2 leaf r (fun j => U j && !β ((x + n - j) % n))
    (fun j => (V j ^^ (Sp j && decide (j < x))) && ν ((j + n - x) % n)) (x :: A) (M.erase x)
    (fun i hi => by rcases List.mem_cons.mp hi with rfl | hi; exacts [hxn, hA i hi]) ws
    (WinChain.mono (fun lo hi h => by rw [hchild] at h; exact h) ws 0 hw)
    (by rw [List.length_erase_of_mem hx, hlen]; rfl)
    (fun y hy => by
      have hy' := List.mem_of_mem_erase hy
      refine ⟨(hMV y hy').1, ?_⟩
      have hVy := (hMV y hy').2
      have hS0 : (Sp y && decide (y < x)) = false := by
        cases hs : Sp y
        · rfl
        · have := hlo y hy' (by rw [enc_bit _ (hMV y hy').1]; exact hs)
          simp [show ¬ y < x by omega]
      simp only [hVy, hS0, Bool.xor_false, Bool.true_and]
      exact hν x hx y hy)
    (fun j hj hU => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hU
      obtain ⟨y, hy, hb⟩ := hcov j hj hU.1
      refine ⟨y, (List.mem_erase_of_ne ?_).mpr hy, hb⟩
      rintro rfl
      rw [hU.2] at hb; exact absurd hb (by decide))
    (fun a ha b hb => hν a (List.mem_of_mem_erase ha) b (by
      rw [List.erase_comm] at hb; exact List.mem_of_mem_erase hb))
  refine ⟨L, hL.trans ?_, hl'⟩
  rw [List.cons_append]
  exact List.perm_middle.symm.trans (List.Perm.append_left A (List.perm_cons_erase hx).symm)

/-- the subtree of the first choice `x` of the class of `0` and `d` (no difference from `±pre`), second choice in
`[lo, hi)` -/
def clsX (n BM : Nat) (lift : List Nat → Bool) (pre : List Nat) (d x lo hi : Nat) : Bool :=
  fc (forb n pre) fun F => fc (Nat.pow 256 n) fun P => fc (mkE n fun _ => true) fun O1 =>
  fc (per n (bitAt BM)) fun B2 => fc (per' n (bitAt BM)) fun G => fc (per n fun k => Bool.not (bitAt F k)) fun C =>
  srchX (leafL lift) B2 G C (Nat.sub (Nat.mul O1 (Nat.succ P)) G) P (Nat.mul O1 P) O1 (Nat.mul 8 n) (Nat.add (Nat.mul 8 n) 7) 6 x lo hi
    (Nat.land (Nat.land O1 (Nat.shiftRight (Nat.mul G (Nat.pow 256 0)) (Nat.mul 8 n))) (Nat.shiftRight (Nat.mul G (Nat.pow 256 d)) (Nat.mul 8 n)))
    (Nat.land (Nat.land O1 (Nat.shiftRight (Nat.mul C (Nat.pow 256 0)) (Nat.mul 8 n))) (Nat.shiftRight (Nat.mul C (Nat.pow 256 d)) (Nat.mul 8 n)))
    (List.cons (Nat.pow 256 d) (List.cons (Nat.pow 256 0) List.nil))

/-- the two-level slice: class number `a`, first choice `x`, second choice in `[lo, hi)` -/
def sliceX (n BM : Nat) (lift : List Nat → Bool) (ds : List Nat) (a x lo hi : Nat) : Bool :=
  clsX n BM lift (ds.take a) (ds.getD a 0) x lo hi

/-- the windows of one class: `(hi, [])` = the first-choice window `[lo, hi)` in one check; `(lo + 1, ws)` = the first
choice `lo` alone, its second choice in the windows `ws` -/
def WinsX (n BM : ℕ) (lift : List ℕ → Bool) (pre : List ℕ) (d : ℕ) : ℕ → List (ℕ × List ℕ) → Prop
  | lo, [] => n ≤ lo
  | lo, (hi, []) :: ws => clsW n BM lift pre d lo hi = true ∧ WinsX n BM lift pre d hi ws
  | lo, (hi, w :: ws2) :: ws => hi = lo + 1 ∧ WinChain (fun a b => clsX n BM lift pre d lo a b) n 0 (w :: ws2) ∧
      WinsX n BM lift pre d hi ws

theorem winsX_ok {n BM : ℕ} (hn0 : 0 < n) (hn : n < 255)
    (hβ : ((Finset.range n).filter fun j => bitAt BM j = true).card ≤ 127)
    (lift : List ℕ → Bool) (pre : List ℕ) {d : ℕ} (hd : d < n) (ws : List (ℕ × List ℕ))
    (hw : WinsX n BM lift pre d 0 ws) : ClsOK n BM lift pre d := by
  intro M hM hMn hcov hperm
  set β : ℕ → Bool := bitAt BM with hβdef
  set ν : ℕ → Bool := fun k => !bitAt (forb n pre) k with hνdef
  set U0 : ℕ → Bool := fun j => ((fun _ => true) j && !β ((0 + n - j) % n)) && !β ((d + n - j) % n) with hU0
  set V0 : ℕ → Bool := fun j => ((fun _ => true) j && ν ((j + n - 0) % n)) && ν ((j + n - d) % n) with hV0
  set R0 := enc n (fun _ => true) * (256 ^ n + 1) - per' n β with hR0
  have e : ∀ lo hi, clsW n BM lift pre d lo hi = srchW (leafL lift) (enc (2 * n) fun k => β (k % n)) (per' n β)
      (enc (2 * n) fun k => ν (k % n)) R0 (256 ^ n) (enc n (fun _ => true) * 256 ^ n) (enc n fun _ => true) (8 * n)
      (8 * n + 7) 7 lo hi (enc n U0) (enc n V0) ([d, 0].map fun i => 256 ^ i) := by
    intro lo hi
    have e1 : clsW n BM lift pre d lo hi = srchW (leafL lift) (per n β) (per' n β) (per n ν)
        (mkE n (fun _ => true) * (256 ^ n + 1) - per' n β) (256 ^ n) (mkE n (fun _ => true) * 256 ^ n)
        (mkE n fun _ => true) (8 * n) (8 * n + 7) 7 lo hi
        ((mkE n (fun _ => true) &&& ((per' n β * 256 ^ 0) >>> (8 * n))) &&& ((per' n β * 256 ^ d) >>> (8 * n)))
        ((mkE n (fun _ => true) &&& ((per n ν * 256 ^ 0) >>> (8 * n))) &&& ((per n ν * 256 ^ d) >>> (8 * n)))
        ([d, 0].map fun i => 256 ^ i) := rfl
    rw [e1, mkE_eq, per_eq, per_eq, row' β _ hn0, row' β _ hd, row ν _ hn0, row ν _ hd]
  have eX : ∀ x lo hi, clsX n BM lift pre d x lo hi = srchX (leafL lift) (enc (2 * n) fun k => β (k % n)) (per' n β)
      (enc (2 * n) fun k => ν (k % n)) R0 (256 ^ n) (enc n (fun _ => true) * 256 ^ n) (enc n fun _ => true) (8 * n)
      (8 * n + 7) 6 x lo hi (enc n U0) (enc n V0) ([d, 0].map fun i => 256 ^ i) := by
    intro x lo hi
    have e1 : clsX n BM lift pre d x lo hi = srchX (leafL lift) (per n β) (per' n β) (per n ν)
        (mkE n (fun _ => true) * (256 ^ n + 1) - per' n β) (256 ^ n) (mkE n (fun _ => true) * 256 ^ n)
        (mkE n fun _ => true) (8 * n) (8 * n + 7) 6 x lo hi
        ((mkE n (fun _ => true) &&& ((per' n β * 256 ^ 0) >>> (8 * n))) &&& ((per' n β * 256 ^ d) >>> (8 * n)))
        ((mkE n (fun _ => true) &&& ((per n ν * 256 ^ 0) >>> (8 * n))) &&& ((per n ν * 256 ^ d) >>> (8 * n)))
        ([d, 0].map fun i => 256 ^ i) := rfl
    rw [e1, mkE_eq, per_eq, per_eq, row' β _ hn0, row' β _ hd, row ν _ hn0, row ν _ hd]
  have hlen : M.length = 7 + 1 := hM
  have pr0 : ∀ y ∈ M, ν ((y + n - 0) % n) = true ∧ ν ((y + n - d) % n) = true := by
    intro y hy
    have p1 := List.perm_cons_erase hy
    have h1 := hperm 0 y (d :: M.erase y) (((p1.cons d).trans (List.Perm.swap y d _)).cons 0)
    have h2 := hperm d y (0 :: M.erase y) ((List.Perm.swap d 0 M).trans (((p1.cons 0).trans (List.Perm.swap y 0 _)).cons d))
    exact ⟨by simp only [hνdef, h1]; rfl, by simp only [hνdef, h2]; rfl⟩
  have hMV : Sub n M V0 := by
    intro y hy
    refine ⟨hMn y hy, ?_⟩
    simp only [hV0, (pr0 y hy).1, (pr0 y hy).2, Bool.and_self]
  have hcov' : ∀ j < n, U0 j = true → ∃ x ∈ M, β ((x + n - j) % n) = true := by
    intro j hj hU
    simp only [hU0, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hU
    obtain ⟨x, hx, hb⟩ := hcov j hj
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hU.1] at hb; exact absurd hb (by decide)
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [hU.2] at hb; exact absurd hb (by decide)
      · exact ⟨x, hx, hb⟩
  have hν' : ∀ x ∈ M, ∀ y ∈ M.erase x, ν ((y + n - x) % n) = true := by
    intro x hx y hy
    have p1 := (List.perm_cons_erase hx).trans ((List.perm_cons_erase hy).cons x)
    have h1 := hperm x y (0 :: d :: (M.erase x).erase y) (((p1.cons d).cons 0).trans
      ((((List.Perm.swap x d _).trans ((List.Perm.swap y d _).cons x)).cons 0).trans
        ((List.Perm.swap x 0 _).trans ((List.Perm.swap y 0 _).cons x))))
    simp only [hνdef, h1]; rfl
  have hA : ∀ i ∈ [d, 0], i < n := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> assumption
  obtain ⟨_, Sp, hS, _, y0, hy0, hSy0⟩ := bset_spec hn β hβ R0 7 U0 V0 M hlen hMV hcov'
  have key : ∀ (ws : List (ℕ × List ℕ)) (lo : ℕ), WinsX n BM lift pre d lo ws →
      (∀ y ∈ M, (bset (enc (2 * n) fun k => β (k % n)) R0 (256 ^ n) (enc n (fun _ => true) * 256 ^ n)
        (enc n fun _ => true) (8 * n) (8 * n + 7) 7 (enc n U0) (enc n V0)).testBit (8 * y) = true → lo ≤ y) →
      ∃ L : List ℕ, L.Perm ([d, 0] ++ M) ∧ leafL lift (L.map fun i => 256 ^ i) = true := by
    intro ws
    induction ws with
    | nil =>
      intro lo hw hlo
      have hw' : n ≤ lo := hw
      have := hlo y0 hy0 (by rw [hS, enc_bit _ (hMn y0 hy0)]; exact hSy0)
      have := hMn y0 hy0
      omega
    | cons item ws ih =>
      intro lo hw hlo
      obtain ⟨hi, ws2⟩ := item
      cases ws2 with
      | nil =>
        obtain ⟨hc, hw⟩ := hw
        by_cases hh : ∃ y ∈ M, (bset (enc (2 * n) fun k => β (k % n)) R0 (256 ^ n) (enc n (fun _ => true) * 256 ^ n)
            (enc n fun _ => true) (8 * n) (8 * n + 7) 7 (enc n U0) (enc n V0)).testBit (8 * y) = true ∧ y < hi
        · rw [e] at hc
          exact srchW_spec hn β ν hβ R0 (leafL lift) 7 lo hi U0 V0 [d, 0] M hA hc hlen hMV hcov' hν' hlo hh
        · exact ih hi hw (fun y hy hs => by
            by_contra hlt
            exact hh ⟨y, hy, hs, by omega⟩)
      | cons w ws2 =>
        obtain ⟨rfl, hc, hw⟩ := hw
        by_cases hh : ∃ y ∈ M, (bset (enc (2 * n) fun k => β (k % n)) R0 (256 ^ n) (enc n (fun _ => true) * 256 ^ n)
            (enc n fun _ => true) (8 * n) (8 * n + 7) 7 (enc n U0) (enc n V0)).testBit (8 * y) = true ∧ y < lo + 1
        · obtain ⟨y, hy, hSy, hylt⟩ := hh
          have hly := hlo y hy hSy
          obtain rfl : y = lo := by omega
          exact srchX_spec hn β ν hβ R0 (leafL lift) 6 y U0 V0 [d, 0] M hA (w :: ws2)
            (WinChain.mono (fun a b h => by rw [eX] at h; exact h) (w :: ws2) 0 hc)
            hlen hMV hcov' hν' hlo hy hSy
        · exact ih (lo + 1) hw (fun y hy hs => by
            by_contra hlt
            exact hh ⟨y, hy, hs, by omega⟩)
  obtain ⟨L, hL, hl⟩ := key ws 0 hw (fun _ _ _ => Nat.zero_le _)
  have hLn : ∀ i ∈ L, i < 255 := by
    intro i hi
    have := hL.mem_iff.mp hi
    simp only [List.cons_append, List.nil_append, List.mem_cons] at this
    rcases this with rfl | rfl | h
    · omega
    · omega
    · have := hMn i h; omega
  exact ⟨L, hL, leafL_spec L hLn lift hl⟩

/-- `BlocksTo` with the class windows of `WinsX` -/
def BlocksXTo (n BM : ℕ) (lift : List ℕ → Bool) (ds : List ℕ) (hi : ℕ) :
    ℕ → List (ℕ × List (ℕ × List ℕ)) → Prop
  | a, [] => hi ≤ a
  | a, (m, []) :: ms => seg n BM lift ds a m = true ∧ BlocksXTo n BM lift ds hi (a + m) ms
  | a, (_, w :: ws) :: ms => WinsX n BM lift (ds.take a) (ds.getD a 0) 0 (w :: ws) ∧ BlocksXTo n BM lift ds hi (a + 1) ms

theorem BlocksXTo.get {n BM : ℕ} {lift : List ℕ → Bool} {ds : List ℕ} {hi : ℕ} (hn0 : 0 < n) (hn : n < 255)
    (hβ : ((Finset.range n).filter fun j => bitAt BM j = true).card ≤ 127) (hds : ∀ d ∈ ds, d < n) :
    ∀ (ms : List (ℕ × List (ℕ × List ℕ))) (a : ℕ), BlocksXTo n BM lift ds hi a ms →
    ∀ k, a ≤ k → k < hi → ∀ hk : k < ds.length, ClsOK n BM lift (ds.take k) ds[k]
  | [], a, h, k, hak, hkh, hk => by have h' : hi ≤ a := h; omega
  | (m, []) :: ms, a, h, k, hak, hkh, hk => by
    rcases Nat.lt_or_ge k (a + m) with h1 | h1
    · have h2 := List.all_eq_true.mp h.1 (k - a) (List.mem_range.mpr (by omega))
      rw [show a + (k - a) = k by omega, show Nat.blt k ds.length = true from Nat.ble_eq.mpr hk] at h2
      have h3 : clsW n BM lift (ds.take k) (ds.getD k 0) 0 n = true := h2
      rw [List.getD_eq_getElem _ _ hk] at h3
      exact wins_ok hn0 hn hβ lift _ (hds _ (List.getElem_mem hk)) [n] ⟨h3, le_rfl⟩
    · exact BlocksXTo.get hn0 hn hβ hds ms (a + m) h.2 k h1 hkh hk
  | (_, w :: ws) :: ms, a, h, k, hak, hkh, hk => by
    rcases Nat.eq_or_lt_of_le hak with rfl | h1
    · have h3 := h.1
      rw [List.getD_eq_getElem _ _ hk] at h3
      exact winsX_ok hn0 hn hβ lift _ (hds _ (List.getElem_mem hk)) _ h3
    · exact BlocksXTo.get hn0 hn hβ hds ms (a + 1) h.2 k h1 hkh hk

/-- `clsCase_of_blocks` with two-level slices -/
theorem clsCase_of_blocksX {p g BM lo hi : ℕ} {lift : List ℕ → Bool} {D : List ℕ} (ms : List (ℕ × List (ℕ × List ℕ)))
    (hp : p.Prime) (h11 : 11 < p) (hg : genOK p g = true) (hn0 : 0 < p / 2) (hn : p / 2 < 255)
    (hb : bmOK p g BM = true) (hcard : cardOK (p / 2) BM = true) (hds : dsOK (p / 2) D = true)
    (hB : LogLiftSpec p g lift) (hc : BlocksXTo (p / 2) BM lift D hi lo ms) : ClsCase p g D lo hi := by
  have hβ := cardOK_spec hn hcard
  have hdn := dsOK_lt hds
  intro a h0 hmono h9 hhi hlo
  refine cls_core hp h11 hg hB (First (p / 2) D lo hi)
    (fun P h1 h2 h3 h4 => search_core hn0 hn hb hcard hds
      (fun k hk1 hk2 hk => BlocksXTo.get hn0 hn hβ hdn ms lo hc k hk1 hk2 hk) P h1 h2 h3 h4) a h0 hmono h9 ?_
  intro ls hls hfold k hk hP hmin
  have hPL := pairL_iff hp h11 hg ls hls a hfold
  constructor
  · by_contra h
    obtain ⟨i, j, hij, hr⟩ := (hPL _).mp hP
    exact hlo i j hij k (by omega) hr
  · by_contra h
    obtain ⟨i, j, hij, k0, hk0, hr⟩ := hhi
    exact hmin k0 (by omega) ((hPL _).mpr ⟨i, j, hij, hr⟩)

/-- `clsTail_of_blocks` with two-level slices -/
theorem clsTail_of_blocksX {p g BM lo : ℕ} {lift : List ℕ → Bool} {D : List ℕ} (ms : List (ℕ × List (ℕ × List ℕ)))
    (hp : p.Prime) (h11 : 11 < p) (hg : genOK p g = true) (hn0 : 0 < p / 2) (hn : p / 2 < 255)
    (hb : bmOK p g BM = true) (hcard : cardOK (p / 2) BM = true) (hds : dsOK (p / 2) D = true)
    (hB : LogLiftSpec p g lift) (hc : BlocksXTo (p / 2) BM lift D D.length lo ms) : ClsTail p g D lo := by
  have hβ := cardOK_spec hn hcard
  have hdn := dsOK_lt hds
  intro a h0 hmono h9 hlo
  refine cls_core hp h11 hg hB (First (p / 2) D lo D.length)
    (fun P h1 h2 h3 h4 => search_core hn0 hn hb hcard hds
      (fun k hk1 hk2 hk => BlocksXTo.get hn0 hn hβ hdn ms lo hc k hk1 hk2 hk) P h1 h2 h3 h4) a h0 hmono h9 ?_
  intro ls hls hfold k hk hP hmin
  refine ⟨?_, hk⟩
  by_contra h
  obtain ⟨i, j, hij, hr⟩ := (pairL_iff hp h11 hg ls hls a hfold _).mp hP
  exact hlo i j hij k (by omega) hr



/-! ### p = 499 -/


def HL499 : List (List ℕ) := [[0, 1, 21, 45, 85, 120, 123, 124, 147, 246]]

def ds499 : List ℕ := [0, 124, 27, 45, 78, 120, 17, 38, 62, 85, 88, 100, 118, 2, 9, 10, 13, 14, 16, 19, 20, 21, 22, 23, 26, 30, 31, 34, 43, 48, 55, 56, 59, 66, 67, 81, 82, 84, 89, 92, 96, 106, 107, 109, 113, 116, 117, 119, 5, 6, 7, 8, 15, 28, 29, 32, 33, 39, 42, 44, 47, 49, 50, 51, 53, 54, 57, 58, 60, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 76, 77, 79, 80, 83, 90, 91, 93, 94, 95, 97, 108, 110, 112, 114, 115, 121, 1, 4, 11, 18, 25, 35, 36, 37, 40, 41, 46, 52, 75, 86, 87, 98, 101, 103, 104, 122, 12, 61, 111, 3, 99, 105, 24, 102, 123]

set_option maxRecDepth 100000 in
theorem hard499_0 : L11.LL 499 5 [0, 1, 21, 45, 85, 120, 123, 124, 147, 246] :=
  L11.hardLL (Vs := [283]) (by norm_num) (by norm_num) rfl (by decide) (by decide +kernel) (by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl
    · exact L11.canon_LLv (w := 1) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))

theorem hardAll499 : ∀ L ∈ HL499, L11.LL 499 5 L := by
  intro L hL
  simp only [HL499, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl
  · exact hard499_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_0 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 0 1 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_1 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 1 0 43 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_2 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 1 43 114 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_3 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 1 114 180 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_4 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 1 180 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_5 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 2 0 44 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_6 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 2 44 112 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_7 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 2 112 216 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_8 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 2 216 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_9 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 3 0 70 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_10 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 3 70 175 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_11 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 3 175 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_12 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 4 10 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_13 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 10 0 57 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_14 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 10 57 153 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_15 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 10 153 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_16 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 11 12 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_17 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 12 0 86 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_18 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 12 86 168 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_19 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 12 168 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_20 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 13 17 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_21 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 17 0 90 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_22 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 17 90 183 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_23 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 17 183 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_24 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 18 19 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_25 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 19 0 67 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_26 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 19 67 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_27 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 19 157 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_28 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 20 22 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_29 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 22 0 53 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_30 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 22 53 129 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_31 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 22 129 242 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_32 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 22 242 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_33 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 23 0 81 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_34 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 23 81 203 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_35 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 23 203 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_36 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 24 35 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_37 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 35 0 82 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_38 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 35 82 161 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_39 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 35 161 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_40 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 36 43 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_41 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 43 0 129 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_42 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 43 129 212 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_43 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 43 212 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_44 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 44 46 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_45 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 46 0 118 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_46 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 46 118 169 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_47 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 46 169 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_48 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 47 0 64 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_49 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 47 64 142 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_50 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 47 142 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_51 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 48 53 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_52 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 53 0 99 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_53 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 53 99 149 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_54 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 53 149 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_55 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 54 58 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_56 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 58 0 96 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_57 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 58 96 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_58 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 58 191 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_59 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 59 83 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_60 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 83 0 94 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_61 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 83 94 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_62 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 84 86 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_63 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 86 0 110 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_64 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 86 110 193 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_65 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 86 193 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_66 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 87 0 90 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_67 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 87 90 176 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_68 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 87 176 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_69 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 88 99 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_70 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 99 0 140 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_71 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 99 140 216 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_72 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 99 216 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_73 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 100 107 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_74 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 107 0 90 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_75 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 107 90 200 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_76 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 107 200 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_77 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 108 112 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_78 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 112 0 108 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_79 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 112 108 248 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_80 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 112 248 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_81 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 113 118 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_82 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 118 0 77 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_83 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 118 77 169 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_84 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 118 169 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_85 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 119 121 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_86 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 121 0 127 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_87 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 121 127 234 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_88 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 121 234 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_89 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 122 0 132 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_90 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 122 132 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_91 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 123 140 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_92 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 140 0 111 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_93 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 140 111 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_94 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 141 145 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_95 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 145 0 111 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_96 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 145 111 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_97 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 146 148 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_98 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 148 0 146 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_99 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 148 146 235 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_100 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 148 235 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_101 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 149 0 170 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_102 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 149 170 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_103 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 150 154 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_104 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 154 0 176 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_105 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 154 176 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_106 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 155 169 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_107 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 169 0 100 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_108 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 169 100 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_109 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 170 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_110 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 179 0 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_111 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 179 181 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_112 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 180 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_113 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 191 0 210 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_114 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 191 210 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_115 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 192 193 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_116 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 193 0 209 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_117 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 193 209 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_118 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 194 201 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_119 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 201 0 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_120 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 201 181 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_121 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 202 209 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_122 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 209 0 200 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_123 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 209 200 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_124 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 210 233 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_125 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 233 0 210 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_126 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 233 210 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_127 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 234 235 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_128 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 235 0 247 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_129 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 235 247 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_130 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 236 247 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_131 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 247 0 117 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_132 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 247 117 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_133 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 248 0 142 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_134 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 5 248 142 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_135 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 0 3 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_136 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 3 0 90 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_137 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 3 90 233 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_138 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 3 233 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_139 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 4 29 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_140 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 29 0 79 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_141 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 29 79 202 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_142 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 29 202 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_143 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 30 38 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_144 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 38 0 63 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_145 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 38 63 208 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_146 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 38 208 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_147 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 39 41 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_148 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 41 0 87 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_149 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 41 87 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_150 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 42 0 98 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_151 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 42 98 215 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_152 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 42 215 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_153 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 43 46 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_154 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 46 0 121 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_155 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 46 121 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_156 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 47 53 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_157 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 53 0 135 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_158 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 53 135 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_159 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 54 55 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_160 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 55 0 108 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_161 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 55 108 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_162 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 56 60 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_163 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 60 0 102 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_164 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 60 102 241 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_165 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 60 241 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_166 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 61 65 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_167 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 65 0 100 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_168 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 65 100 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_169 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 66 0 153 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_170 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 66 153 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_171 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 67 86 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_172 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 86 0 153 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_173 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 86 153 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_174 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 87 89 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_175 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 89 0 82 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_176 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 89 82 184 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_177 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 89 184 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_178 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 90 0 121 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_179 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 90 121 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_180 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 91 96 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_181 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 96 0 154 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_182 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 96 154 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_183 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 97 101 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_184 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 101 0 155 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_185 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 101 155 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_186 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 102 118 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_187 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 118 0 131 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_188 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 118 131 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_189 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 119 126 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_190 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 126 0 192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_191 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 126 192 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_192 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 127 130 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_193 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 130 0 153 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_194 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 130 153 216 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_195 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 130 216 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_196 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 131 136 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_197 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 136 0 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_198 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 136 167 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_199 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 137 150 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_200 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 150 0 190 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_201 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 150 190 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_202 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 151 155 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_203 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 155 0 189 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_204 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 155 189 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_205 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 156 161 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_206 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 161 0 168 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_207 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 161 168 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_208 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 162 164 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_209 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 164 0 202 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_210 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 164 202 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_211 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 165 0 170 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_212 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 165 170 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_213 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 166 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_214 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 167 0 143 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_215 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 167 143 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_216 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 168 0 113 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_217 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 168 113 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_218 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 169 183 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_219 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 183 0 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_220 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 183 181 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_221 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 184 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_222 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 191 0 185 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_223 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 191 185 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_224 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 192 0 112 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_225 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 192 112 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_226 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 193 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_227 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 197 0 212 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_228 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 197 212 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_229 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 198 212 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_230 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 212 0 190 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_231 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 212 190 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_232 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 213 234 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_233 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 234 0 227 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_234 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 234 227 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_235 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 235 236 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_236 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 236 0 215 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_237 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 236 215 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_238 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 237 241 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_239 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 241 0 216 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_240 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 241 216 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_241 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 242 244 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_242 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 244 0 174 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_243 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 244 174 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_244 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 6 245 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_245 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 0 6 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_246 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 6 0 164 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_247 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 6 164 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_248 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 7 14 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_249 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 14 0 184 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_250 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 14 184 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_251 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 15 18 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_252 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 18 0 106 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_253 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 18 106 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_254 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 19 24 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_255 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 24 0 152 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_256 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 24 152 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_257 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 25 29 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_258 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 29 0 118 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_259 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 29 118 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_260 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 30 46 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_261 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 46 0 132 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_262 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 46 132 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_263 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 47 54 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_264 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 54 0 150 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_265 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 54 150 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_266 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 55 57 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_267 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 57 0 115 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_268 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 57 115 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_269 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 58 0 190 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_270 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 58 190 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_271 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 59 64 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_272 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 64 0 155 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_273 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 64 155 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_274 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 65 70 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_275 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 70 0 187 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_276 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 70 187 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_277 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 71 89 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_278 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 89 0 143 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_279 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 89 143 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_280 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 90 92 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_281 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 92 0 140 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_282 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 92 140 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_283 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 93 0 135 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_284 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 93 135 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_285 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 94 95 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_286 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 95 0 146 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_287 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 95 146 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_288 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 96 0 151 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_289 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 96 151 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_290 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 97 111 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_291 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 111 0 161 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_292 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 111 161 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_293 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 112 119 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_294 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 119 0 139 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_295 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 119 139 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_296 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 120 140 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_297 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 140 0 226 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_298 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 140 226 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_299 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 141 164 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_300 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 164 169 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_301 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 169 0 246 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_302 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 169 246 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_303 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 170 172 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_304 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 172 0 206 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_305 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 172 206 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_306 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 173 180 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_307 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 180 0 224 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_308 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 180 224 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_309 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 181 215 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_310 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 215 0 203 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_311 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 215 203 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_312 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 216 218 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_313 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 218 0 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_314 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 218 181 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_315 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 219 0 182 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_316 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 219 182 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_317 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 220 223 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_318 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 223 230 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_319 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 230 237 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_320 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 237 239 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_321 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 239 243 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_322 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 7 243 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_323 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 0 2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_324 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 2 0 132 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_325 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 2 132 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_326 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 3 26 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_327 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 26 0 164 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_328 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 26 164 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_329 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 27 28 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_330 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 28 0 178 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_331 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 28 178 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_332 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 29 37 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_333 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 37 0 153 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_334 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 37 153 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_335 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 38 40 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_336 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 40 0 168 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_337 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 40 168 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_338 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 41 0 121 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_339 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 41 121 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_340 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 42 43 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_341 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 43 0 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_342 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 43 179 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_343 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 44 0 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_344 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 44 197 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_345 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 45 52 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_346 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 52 0 168 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_347 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 52 168 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_348 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 53 54 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_349 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 54 0 194 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_350 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 54 194 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_351 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 55 59 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_352 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 59 0 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_353 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 59 181 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_354 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 60 61 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_355 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 61 0 215 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_356 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 61 215 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_357 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 62 64 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_358 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 64 0 149 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_359 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 64 149 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_360 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 65 0 221 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_361 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 65 221 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_362 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 66 77 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_363 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 77 0 172 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_364 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 77 172 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_365 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 78 85 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_366 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 85 0 221 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_367 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 85 221 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_368 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 86 88 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_369 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 88 0 188 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_370 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 88 188 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_371 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 89 95 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_372 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 95 0 245 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_373 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 95 245 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_374 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 96 117 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_375 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 117 0 238 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_376 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 117 238 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_377 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 118 128 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_378 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 128 0 212 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_379 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 128 212 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_380 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 129 141 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_381 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 141 149 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_382 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 149 154 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_383 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 154 160 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_384 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 160 163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_385 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 163 164 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_386 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 164 0 224 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_387 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 164 224 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_388 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 165 166 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_389 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 166 0 209 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_390 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 166 209 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_391 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 167 0 218 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_392 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 167 218 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_393 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 168 196 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_394 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 196 221 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_395 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 221 235 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_396 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 235 240 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_397 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 240 243 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_398 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 8 243 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_399 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 0 9 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_400 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 9 0 194 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_401 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 9 194 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_402 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 10 14 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_403 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 14 0 199 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_404 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 14 199 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_405 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 15 18 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_406 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 18 0 185 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_407 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 18 185 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_408 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 19 48 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_409 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 48 0 221 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_410 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 48 221 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_411 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 49 60 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_412 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 60 0 168 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_413 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 60 168 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_414 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 61 67 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_415 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 67 0 168 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_416 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 67 168 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_417 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 68 104 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_418 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 104 113 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_419 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 113 0 190 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_420 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 113 190 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_421 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 114 116 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_422 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 116 0 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_423 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 116 167 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_424 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 117 119 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_425 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 119 0 215 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_426 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 119 215 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_427 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 120 128 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_428 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 128 0 224 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_429 : PLift (sliceX 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 128 224 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_430 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 129 137 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_431 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 137 140 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_432 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 140 141 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_433 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 141 153 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_434 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 153 161 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_435 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 161 164 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_436 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 164 165 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_437 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 165 176 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_438 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 176 193 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_439 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 193 201 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_440 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 201 217 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_441 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 217 225 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_442 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 225 230 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_443 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 230 236 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_444 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 236 239 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_445 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 239 240 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_446 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 240 242 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_447 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 242 243 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch499_5_448 : PLift (slice 249 353403921687824010526987434077456596122182067958542638256570388329898772999 (L11.liftH 499 5 HL499) ds499 9 243 249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem item499_5 : ClsCase 499 5 [0, 124, 27, 45, 78, 120, 17, 38, 62, 85] 5 10 :=
  clsCase_congr (by norm_num) (by decide) (clsCase_of_blocksX (BM := 353403921687824010526987434077456596122182067958542638256570388329898772999) (lift := (L11.liftH 499 5 HL499)) (D := ds499) [(1, [(1, []), (2, [43, 114, 180, 249]), (3, [44, 112, 216, 249]), (4, [70, 175, 249]), (10, []), (11, [57, 153, 249]), (12, []), (13, [86, 168, 249]), (17, []), (18, [90, 183, 249]), (19, []), (20, [67, 157, 249]), (22, []), (23, [53, 129, 242, 249]), (24, [81, 203, 249]), (35, []), (36, [82, 161, 249]), (43, []), (44, [129, 212, 249]), (46, []), (47, [118, 169, 249]), (48, [64, 142, 249]), (53, []), (54, [99, 149, 249]), (58, []), (59, [96, 191, 249]), (83, []), (84, [94, 249]), (86, []), (87, [110, 193, 249]), (88, [90, 176, 249]), (99, []), (100, [140, 216, 249]), (107, []), (108, [90, 200, 249]), (112, []), (113, [108, 248, 249]), (118, []), (119, [77, 169, 249]), (121, []), (122, [127, 234, 249]), (123, [132, 249]), (140, []), (141, [111, 249]), (145, []), (146, [111, 249]), (148, []), (149, [146, 235, 249]), (150, [170, 249]), (154, []), (155, [176, 249]), (169, []), (170, [100, 249]), (179, []), (180, [181, 249]), (191, []), (192, [210, 249]), (193, []), (194, [209, 249]), (201, []), (202, [181, 249]), (209, []), (210, [200, 249]), (233, []), (234, [210, 249]), (235, []), (236, [247, 249]), (247, []), (248, [117, 249]), (249, [142, 249])]), (1, [(3, []), (4, [90, 233, 249]), (29, []), (30, [79, 202, 249]), (38, []), (39, [63, 208, 249]), (41, []), (42, [87, 249]), (43, [98, 215, 249]), (46, []), (47, [121, 249]), (53, []), (54, [135, 249]), (55, []), (56, [108, 249]), (60, []), (61, [102, 241, 249]), (65, []), (66, [100, 249]), (67, [153, 249]), (86, []), (87, [153, 249]), (89, []), (90, [82, 184, 249]), (91, [121, 249]), (96, []), (97, [154, 249]), (101, []), (102, [155, 249]), (118, []), (119, [131, 249]), (126, []), (127, [192, 249]), (130, []), (131, [153, 216, 249]), (136, []), (137, [167, 249]), (150, []), (151, [190, 249]), (155, []), (156, [189, 249]), (161, []), (162, [168, 249]), (164, []), (165, [202, 249]), (166, [170, 249]), (167, []), (168, [143, 249]), (169, [113, 249]), (183, []), (184, [181, 249]), (191, []), (192, [185, 249]), (193, [112, 249]), (197, []), (198, [212, 249]), (212, []), (213, [190, 249]), (234, []), (235, [227, 249]), (236, []), (237, [215, 249]), (241, []), (242, [216, 249]), (244, []), (245, [174, 249]), (249, [])]), (1, [(6, []), (7, [164, 249]), (14, []), (15, [184, 249]), (18, []), (19, [106, 249]), (24, []), (25, [152, 249]), (29, []), (30, [118, 249]), (46, []), (47, [132, 249]), (54, []), (55, [150, 249]), (57, []), (58, [115, 249]), (59, [190, 249]), (64, []), (65, [155, 249]), (70, []), (71, [187, 249]), (89, []), (90, [143, 249]), (92, []), (93, [140, 249]), (94, [135, 249]), (95, []), (96, [146, 249]), (97, [151, 249]), (111, []), (112, [161, 249]), (119, []), (120, [139, 249]), (140, []), (141, [226, 249]), (164, []), (169, []), (170, [246, 249]), (172, []), (173, [206, 249]), (180, []), (181, [224, 249]), (215, []), (216, [203, 249]), (218, []), (219, [181, 249]), (220, [182, 249]), (223, []), (230, []), (237, []), (239, []), (243, []), (249, [])]), (1, [(2, []), (3, [132, 249]), (26, []), (27, [164, 249]), (28, []), (29, [178, 249]), (37, []), (38, [153, 249]), (40, []), (41, [168, 249]), (42, [121, 249]), (43, []), (44, [179, 249]), (45, [197, 249]), (52, []), (53, [168, 249]), (54, []), (55, [194, 249]), (59, []), (60, [181, 249]), (61, []), (62, [215, 249]), (64, []), (65, [149, 249]), (66, [221, 249]), (77, []), (78, [172, 249]), (85, []), (86, [221, 249]), (88, []), (89, [188, 249]), (95, []), (96, [245, 249]), (117, []), (118, [238, 249]), (128, []), (129, [212, 249]), (141, []), (149, []), (154, []), (160, []), (163, []), (164, []), (165, [224, 249]), (166, []), (167, [209, 249]), (168, [218, 249]), (196, []), (221, []), (235, []), (240, []), (243, []), (249, [])]), (1, [(9, []), (10, [194, 249]), (14, []), (15, [199, 249]), (18, []), (19, [185, 249]), (48, []), (49, [221, 249]), (60, []), (61, [168, 249]), (67, []), (68, [168, 249]), (104, []), (113, []), (114, [190, 249]), (116, []), (117, [167, 249]), (119, []), (120, [215, 249]), (128, []), (129, [224, 249]), (137, []), (140, []), (141, []), (153, []), (161, []), (164, []), (165, []), (176, []), (193, []), (201, []), (217, []), (225, []), (230, []), (236, []), (239, []), (240, []), (242, []), (243, []), (249, [])])]
      (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (L11.liftH_spec (by norm_num) (by norm_num) hardAll499) ⟨⟨srch499_5_0.down, ⟨rfl, ⟨srch499_5_1.down, ⟨srch499_5_2.down, ⟨srch499_5_3.down, ⟨srch499_5_4.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨rfl, ⟨srch499_5_5.down, ⟨srch499_5_6.down, ⟨srch499_5_7.down, ⟨srch499_5_8.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨rfl, ⟨srch499_5_9.down, ⟨srch499_5_10.down, ⟨srch499_5_11.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_12.down, ⟨rfl, ⟨srch499_5_13.down, ⟨srch499_5_14.down, ⟨srch499_5_15.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_16.down, ⟨rfl, ⟨srch499_5_17.down, ⟨srch499_5_18.down, ⟨srch499_5_19.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_20.down, ⟨rfl, ⟨srch499_5_21.down, ⟨srch499_5_22.down, ⟨srch499_5_23.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_24.down, ⟨rfl, ⟨srch499_5_25.down, ⟨srch499_5_26.down, ⟨srch499_5_27.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_28.down, ⟨rfl, ⟨srch499_5_29.down, ⟨srch499_5_30.down, ⟨srch499_5_31.down, ⟨srch499_5_32.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨rfl, ⟨srch499_5_33.down, ⟨srch499_5_34.down, ⟨srch499_5_35.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_36.down, ⟨rfl, ⟨srch499_5_37.down, ⟨srch499_5_38.down, ⟨srch499_5_39.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_40.down, ⟨rfl, ⟨srch499_5_41.down, ⟨srch499_5_42.down, ⟨srch499_5_43.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_44.down, ⟨rfl, ⟨srch499_5_45.down, ⟨srch499_5_46.down, ⟨srch499_5_47.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨rfl, ⟨srch499_5_48.down, ⟨srch499_5_49.down, ⟨srch499_5_50.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_51.down, ⟨rfl, ⟨srch499_5_52.down, ⟨srch499_5_53.down, ⟨srch499_5_54.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_55.down, ⟨rfl, ⟨srch499_5_56.down, ⟨srch499_5_57.down, ⟨srch499_5_58.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_59.down, ⟨rfl, ⟨srch499_5_60.down, ⟨srch499_5_61.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_62.down, ⟨rfl, ⟨srch499_5_63.down, ⟨srch499_5_64.down, ⟨srch499_5_65.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨rfl, ⟨srch499_5_66.down, ⟨srch499_5_67.down, ⟨srch499_5_68.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_69.down, ⟨rfl, ⟨srch499_5_70.down, ⟨srch499_5_71.down, ⟨srch499_5_72.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_73.down, ⟨rfl, ⟨srch499_5_74.down, ⟨srch499_5_75.down, ⟨srch499_5_76.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_77.down, ⟨rfl, ⟨srch499_5_78.down, ⟨srch499_5_79.down, ⟨srch499_5_80.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_81.down, ⟨rfl, ⟨srch499_5_82.down, ⟨srch499_5_83.down, ⟨srch499_5_84.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_85.down, ⟨rfl, ⟨srch499_5_86.down, ⟨srch499_5_87.down, ⟨srch499_5_88.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨rfl, ⟨srch499_5_89.down, ⟨srch499_5_90.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_91.down, ⟨rfl, ⟨srch499_5_92.down, ⟨srch499_5_93.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_94.down, ⟨rfl, ⟨srch499_5_95.down, ⟨srch499_5_96.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_97.down, ⟨rfl, ⟨srch499_5_98.down, ⟨srch499_5_99.down, ⟨srch499_5_100.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨rfl, ⟨srch499_5_101.down, ⟨srch499_5_102.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_103.down, ⟨rfl, ⟨srch499_5_104.down, ⟨srch499_5_105.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_106.down, ⟨rfl, ⟨srch499_5_107.down, ⟨srch499_5_108.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_109.down, ⟨rfl, ⟨srch499_5_110.down, ⟨srch499_5_111.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_112.down, ⟨rfl, ⟨srch499_5_113.down, ⟨srch499_5_114.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_115.down, ⟨rfl, ⟨srch499_5_116.down, ⟨srch499_5_117.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_118.down, ⟨rfl, ⟨srch499_5_119.down, ⟨srch499_5_120.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_121.down, ⟨rfl, ⟨srch499_5_122.down, ⟨srch499_5_123.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_124.down, ⟨rfl, ⟨srch499_5_125.down, ⟨srch499_5_126.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_127.down, ⟨rfl, ⟨srch499_5_128.down, ⟨srch499_5_129.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_130.down, ⟨rfl, ⟨srch499_5_131.down, ⟨srch499_5_132.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨rfl, ⟨srch499_5_133.down, ⟨srch499_5_134.down, Nat.le_of_ble_eq_true rfl⟩⟩, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch499_5_135.down, ⟨rfl, ⟨srch499_5_136.down, ⟨srch499_5_137.down, ⟨srch499_5_138.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_139.down, ⟨rfl, ⟨srch499_5_140.down, ⟨srch499_5_141.down, ⟨srch499_5_142.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_143.down, ⟨rfl, ⟨srch499_5_144.down, ⟨srch499_5_145.down, ⟨srch499_5_146.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_147.down, ⟨rfl, ⟨srch499_5_148.down, ⟨srch499_5_149.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨rfl, ⟨srch499_5_150.down, ⟨srch499_5_151.down, ⟨srch499_5_152.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_153.down, ⟨rfl, ⟨srch499_5_154.down, ⟨srch499_5_155.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_156.down, ⟨rfl, ⟨srch499_5_157.down, ⟨srch499_5_158.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_159.down, ⟨rfl, ⟨srch499_5_160.down, ⟨srch499_5_161.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_162.down, ⟨rfl, ⟨srch499_5_163.down, ⟨srch499_5_164.down, ⟨srch499_5_165.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_166.down, ⟨rfl, ⟨srch499_5_167.down, ⟨srch499_5_168.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨rfl, ⟨srch499_5_169.down, ⟨srch499_5_170.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_171.down, ⟨rfl, ⟨srch499_5_172.down, ⟨srch499_5_173.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_174.down, ⟨rfl, ⟨srch499_5_175.down, ⟨srch499_5_176.down, ⟨srch499_5_177.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨rfl, ⟨srch499_5_178.down, ⟨srch499_5_179.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_180.down, ⟨rfl, ⟨srch499_5_181.down, ⟨srch499_5_182.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_183.down, ⟨rfl, ⟨srch499_5_184.down, ⟨srch499_5_185.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_186.down, ⟨rfl, ⟨srch499_5_187.down, ⟨srch499_5_188.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_189.down, ⟨rfl, ⟨srch499_5_190.down, ⟨srch499_5_191.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_192.down, ⟨rfl, ⟨srch499_5_193.down, ⟨srch499_5_194.down, ⟨srch499_5_195.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch499_5_196.down, ⟨rfl, ⟨srch499_5_197.down, ⟨srch499_5_198.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_199.down, ⟨rfl, ⟨srch499_5_200.down, ⟨srch499_5_201.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_202.down, ⟨rfl, ⟨srch499_5_203.down, ⟨srch499_5_204.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_205.down, ⟨rfl, ⟨srch499_5_206.down, ⟨srch499_5_207.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_208.down, ⟨rfl, ⟨srch499_5_209.down, ⟨srch499_5_210.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨rfl, ⟨srch499_5_211.down, ⟨srch499_5_212.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_213.down, ⟨rfl, ⟨srch499_5_214.down, ⟨srch499_5_215.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨rfl, ⟨srch499_5_216.down, ⟨srch499_5_217.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_218.down, ⟨rfl, ⟨srch499_5_219.down, ⟨srch499_5_220.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_221.down, ⟨rfl, ⟨srch499_5_222.down, ⟨srch499_5_223.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨rfl, ⟨srch499_5_224.down, ⟨srch499_5_225.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_226.down, ⟨rfl, ⟨srch499_5_227.down, ⟨srch499_5_228.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_229.down, ⟨rfl, ⟨srch499_5_230.down, ⟨srch499_5_231.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_232.down, ⟨rfl, ⟨srch499_5_233.down, ⟨srch499_5_234.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_235.down, ⟨rfl, ⟨srch499_5_236.down, ⟨srch499_5_237.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_238.down, ⟨rfl, ⟨srch499_5_239.down, ⟨srch499_5_240.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_241.down, ⟨rfl, ⟨srch499_5_242.down, ⟨srch499_5_243.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_244.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch499_5_245.down, ⟨rfl, ⟨srch499_5_246.down, ⟨srch499_5_247.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_248.down, ⟨rfl, ⟨srch499_5_249.down, ⟨srch499_5_250.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_251.down, ⟨rfl, ⟨srch499_5_252.down, ⟨srch499_5_253.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_254.down, ⟨rfl, ⟨srch499_5_255.down, ⟨srch499_5_256.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_257.down, ⟨rfl, ⟨srch499_5_258.down, ⟨srch499_5_259.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_260.down, ⟨rfl, ⟨srch499_5_261.down, ⟨srch499_5_262.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_263.down, ⟨rfl, ⟨srch499_5_264.down, ⟨srch499_5_265.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_266.down, ⟨rfl, ⟨srch499_5_267.down, ⟨srch499_5_268.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨rfl, ⟨srch499_5_269.down, ⟨srch499_5_270.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_271.down, ⟨rfl, ⟨srch499_5_272.down, ⟨srch499_5_273.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_274.down, ⟨rfl, ⟨srch499_5_275.down, ⟨srch499_5_276.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_277.down, ⟨rfl, ⟨srch499_5_278.down, ⟨srch499_5_279.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_280.down, ⟨rfl, ⟨srch499_5_281.down, ⟨srch499_5_282.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨rfl, ⟨srch499_5_283.down, ⟨srch499_5_284.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_285.down, ⟨rfl, ⟨srch499_5_286.down, ⟨srch499_5_287.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨rfl, ⟨srch499_5_288.down, ⟨srch499_5_289.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_290.down, ⟨rfl, ⟨srch499_5_291.down, ⟨srch499_5_292.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_293.down, ⟨rfl, ⟨srch499_5_294.down, ⟨srch499_5_295.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_296.down, ⟨rfl, ⟨srch499_5_297.down, ⟨srch499_5_298.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_299.down, ⟨srch499_5_300.down, ⟨rfl, ⟨srch499_5_301.down, ⟨srch499_5_302.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_303.down, ⟨rfl, ⟨srch499_5_304.down, ⟨srch499_5_305.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_306.down, ⟨rfl, ⟨srch499_5_307.down, ⟨srch499_5_308.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_309.down, ⟨rfl, ⟨srch499_5_310.down, ⟨srch499_5_311.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_312.down, ⟨rfl, ⟨srch499_5_313.down, ⟨srch499_5_314.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨rfl, ⟨srch499_5_315.down, ⟨srch499_5_316.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_317.down, ⟨srch499_5_318.down, ⟨srch499_5_319.down, ⟨srch499_5_320.down, ⟨srch499_5_321.down, ⟨srch499_5_322.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch499_5_323.down, ⟨rfl, ⟨srch499_5_324.down, ⟨srch499_5_325.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_326.down, ⟨rfl, ⟨srch499_5_327.down, ⟨srch499_5_328.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_329.down, ⟨rfl, ⟨srch499_5_330.down, ⟨srch499_5_331.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_332.down, ⟨rfl, ⟨srch499_5_333.down, ⟨srch499_5_334.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_335.down, ⟨rfl, ⟨srch499_5_336.down, ⟨srch499_5_337.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨rfl, ⟨srch499_5_338.down, ⟨srch499_5_339.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_340.down, ⟨rfl, ⟨srch499_5_341.down, ⟨srch499_5_342.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨rfl, ⟨srch499_5_343.down, ⟨srch499_5_344.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_345.down, ⟨rfl, ⟨srch499_5_346.down, ⟨srch499_5_347.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_348.down, ⟨rfl, ⟨srch499_5_349.down, ⟨srch499_5_350.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_351.down, ⟨rfl, ⟨srch499_5_352.down, ⟨srch499_5_353.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_354.down, ⟨rfl, ⟨srch499_5_355.down, ⟨srch499_5_356.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_357.down, ⟨rfl, ⟨srch499_5_358.down, ⟨srch499_5_359.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨rfl, ⟨srch499_5_360.down, ⟨srch499_5_361.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_362.down, ⟨rfl, ⟨srch499_5_363.down, ⟨srch499_5_364.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_365.down, ⟨rfl, ⟨srch499_5_366.down, ⟨srch499_5_367.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_368.down, ⟨rfl, ⟨srch499_5_369.down, ⟨srch499_5_370.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_371.down, ⟨rfl, ⟨srch499_5_372.down, ⟨srch499_5_373.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_374.down, ⟨rfl, ⟨srch499_5_375.down, ⟨srch499_5_376.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_377.down, ⟨rfl, ⟨srch499_5_378.down, ⟨srch499_5_379.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_380.down, ⟨srch499_5_381.down, ⟨srch499_5_382.down, ⟨srch499_5_383.down, ⟨srch499_5_384.down, ⟨srch499_5_385.down, ⟨rfl, ⟨srch499_5_386.down, ⟨srch499_5_387.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_388.down, ⟨rfl, ⟨srch499_5_389.down, ⟨srch499_5_390.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨rfl, ⟨srch499_5_391.down, ⟨srch499_5_392.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_393.down, ⟨srch499_5_394.down, ⟨srch499_5_395.down, ⟨srch499_5_396.down, ⟨srch499_5_397.down, ⟨srch499_5_398.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch499_5_399.down, ⟨rfl, ⟨srch499_5_400.down, ⟨srch499_5_401.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_402.down, ⟨rfl, ⟨srch499_5_403.down, ⟨srch499_5_404.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_405.down, ⟨rfl, ⟨srch499_5_406.down, ⟨srch499_5_407.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_408.down, ⟨rfl, ⟨srch499_5_409.down, ⟨srch499_5_410.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_411.down, ⟨rfl, ⟨srch499_5_412.down, ⟨srch499_5_413.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_414.down, ⟨rfl, ⟨srch499_5_415.down, ⟨srch499_5_416.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_417.down, ⟨srch499_5_418.down, ⟨rfl, ⟨srch499_5_419.down, ⟨srch499_5_420.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_421.down, ⟨rfl, ⟨srch499_5_422.down, ⟨srch499_5_423.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_424.down, ⟨rfl, ⟨srch499_5_425.down, ⟨srch499_5_426.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_427.down, ⟨rfl, ⟨srch499_5_428.down, ⟨srch499_5_429.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch499_5_430.down, ⟨srch499_5_431.down, ⟨srch499_5_432.down, ⟨srch499_5_433.down, ⟨srch499_5_434.down, ⟨srch499_5_435.down, ⟨srch499_5_436.down, ⟨srch499_5_437.down, ⟨srch499_5_438.down, ⟨srch499_5_439.down, ⟨srch499_5_440.down, ⟨srch499_5_441.down, ⟨srch499_5_442.down, ⟨srch499_5_443.down, ⟨srch499_5_444.down, ⟨srch499_5_445.down, ⟨srch499_5_446.down, ⟨srch499_5_447.down, ⟨srch499_5_448.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩)

end LR11

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H3_R2_H2_R1_H2_R1_H1_R1.H3 := LR11.item499_5
