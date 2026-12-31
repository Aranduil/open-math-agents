import OMAStatements.S_g_sq_sparse_halfspaces
import Mathlib
-- Credit: @iKzN with OpenAI Codex
-- Source: Feldman, COLT 2014, Problem 3, the halfspace question.
-- Filter via the constant and coordinate tests, then use their linear span.

namespace OMA.R_g_sq_sparse_halfspaces_R1
open OMA.S_g_sq_sparse_halfspaces Finset
open scoped Classical

private lemma signs {n r : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsSparseHalfspace r f) (x : Fin n → Bool) : f x = 1 ∨ f x = -1 := by
  obtain ⟨w,t,_,h⟩ := hf
  rw [h x]
  split <;> simp

private lemma unitTest {n : ℕ} {D : (Fin n → Bool) → ℝ}
    (hD : IsProbDist D) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1 ∨ f x = 0) : corr D f f ≤ 1 := by
  rw [← hD.2]
  refine sum_le_sum fun x _ => ?_
  rcases hf x with h|h|h <;> rw [h] <;> simp [hD.1 x]

private lemma narrow {n r : ℕ} {J : Type} [Fintype J] {D f : (Fin n → Bool) → ℝ}
    (hD : IsProbDist D) (hf : IsSparseHalfspace r f)
    (F : J → (Fin n → Bool) → ℝ) (u : ℝ)
    (low : ∀ i, |corr D f (F i)| ≤ u)
    (w : J → ℝ) (q : (Fin n → Bool) → ℝ)
    (rep : ∀ x, q x = ∑ i, w i * F i x)
    (sep : ∀ x, 0 < D x → 0 ≤ f x * q x) :
    ∑ x, D x * |q x| ≤ u * ∑ i, |w i| := by
  calc
    _ = corr D f q := by
      refine sum_congr rfl fun x _ => ?_
      rcases (hD.1 x).eq_or_lt with z|p
      · simp [← z]
      have h := sep x p
      rw [mul_assoc]
      rcases signs hf x with e|e
      · rw [e,one_mul] at h ⊢
        rw [abs_of_nonneg h]
      · rw [e,neg_one_mul] at h ⊢
        rw [abs_of_nonpos (neg_nonneg.mp h)]
    _ = ∑ i, w i * corr D f (F i) := by
      simp only [corr, rep, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
      ring
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_comm u]
      exact le_trans (le_abs_self _) (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (low i) (abs_nonneg _))

private lemma tolerance (r n a C : ℝ) (hr : 1 ≤ r) (hn : 2 ≤ n)
    (ha : 2 ≤ a) (hc : 32 * 2^a ≤ C) :
    1 / (C * (r * Real.log n)^a) ≤ (1 / (4*r))^2 / 2 := by
  have hl : 1/2 ≤ Real.log n := by
    have := Real.log_two_gt_d9
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hn]
  have hrp : 0 < r := by linarith
  have hp : 0 < r * Real.log n := mul_pos hrp (by linarith)
  have he : r ≤ 2 * (r * Real.log n) := by
    nlinarith [mul_le_mul_of_nonneg_left hl hrp.le]
  have big : 32 * r^2 ≤ C * (r * Real.log n)^a := by
    calc
      _ ≤ 32 * (2 * (r * Real.log n))^2 := by gcongr
      _ ≤ 32 * (2 * (r * Real.log n))^a := by
        have e := Real.rpow_le_rpow_of_exponent_le (hr.trans he) ha
        rw [Real.rpow_two] at e
        exact mul_le_mul_of_nonneg_left e (by norm_num)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
  refine (one_div_le_one_div_of_le (by positivity) big).trans_eq ?_
  ring

private lemma cost (n r : ℕ) (k : ℕ) (hn : 2 ≤ n) (hr : 1 ≤ r) (le : r ≤ n) :
    (Fintype.card (Fin k → Option (Fin n × Bool)) : ℝ) * (4 / (1 / (4 * (r : ℝ)))^2) ≤
      64 * 3^k * (n : ℝ)^((k+2 : ℕ) : ℝ) := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have h : (r : ℝ) ≤ n := by exact_mod_cast le
  have d : (Fintype.card (Fin k → Option (Fin n × Bool)) : ℝ) ≤ (3 * (n : ℝ))^k := by
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    gcongr
    linarith
  have eq : 4 / (1 / (4 * (r : ℝ)))^2 = 64 * (r : ℝ)^2 := by
    rw [one_div, inv_pow, div_inv_eq_mul]
    ring
  rw [eq, Real.rpow_natCast]
  calc
    _ ≤ (3 * (n : ℝ))^k * (64 * (n : ℝ)^2) := by gcongr
    _ = _ := by rw [pow_add,mul_pow]; ring

private lemma trim {n : ℕ} {J : Type} [Fintype J]
    (D : (Fin n → Bool) → ℝ) (hD : IsProbDist D)
    (S : Finset ((Fin n → Bool) → ℝ)) (F : J → (Fin n → Bool) → ℝ)
    (hu : ∀ i x, F i x = 0 ∨ F i x = 1)
    (u : ℝ)
    (cap : ∀ T ⊆ S, ∀ h, corr D h h ≤ 1 → (∀ f ∈ T, u ≤ corr D f h) →
      (T.card : ℝ) ≤ 2 / u^2) :
    ∃ T ⊆ S, (∀ f ∈ T, ∀ i, |corr D f (F i)| ≤ u) ∧
      (S.card : ℝ) ≤ T.card + Fintype.card J * (4 / u^2) := by
  let B (h : (Fin n → Bool) → ℝ) := S.filter fun f => u ≤ corr D f h
  have one (h) (hh : corr D h h ≤ 1) : ((B h).card : ℝ) ≤ 2 / u^2 := by
    exact cap (B h) (filter_subset _ _) h hh (fun _ hf => (mem_filter.mp hf).2)
  let A (i : J) := B (F i) ∪ B (fun x => -F i x)
  have size (i : J) : ((A i).card : ℝ) ≤ 4 / u^2 := by
    have e : ((A i).card : ℝ) ≤ ((B (F i)).card : ℝ) + (B (fun x => -F i x)).card :=
      by exact_mod_cast card_union_le _ _
    have ep := one (F i) (unitTest hD (by
      intro x
      rcases hu i x with h|h <;> simp [h]))
    have en := one (fun x => -F i x) (unitTest hD (by
      intro x
      rcases hu i x with h|h <;> simp [h]))
    exact e.trans ((add_le_add ep en).trans_eq (by ring))
  let U := univ.biUnion A
  refine ⟨S \ U, sdiff_subset, ?_, ?_⟩
  · intro f hf i
    have miss : f ∉ A i := fun e => (mem_sdiff.mp hf).2 (mem_biUnion.mpr ⟨i,mem_univ _,e⟩)
    have mem := (mem_sdiff.mp hf).1
    have p : ¬u ≤ corr D f (F i) := fun h =>
      miss (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem,h⟩)))
    have q : ¬u ≤ corr D f (fun x => -F i x) := fun h =>
      miss (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem,h⟩)))
    have neg : corr D f (fun x => -F i x) = -corr D f (F i) := by
      simp only [corr,mul_neg,sum_neg_distrib]
    rw [neg] at q
    exact abs_le.mpr ⟨by linarith, (lt_of_not_ge p).le⟩
  · have c : S.card ≤ (S \ U).card + U.card := by
      refine le_trans (card_le_card ?_) (card_union_le (S \ U) U)
      intro f hf
      by_cases h : f ∈ U <;> simp [hf,h]
    have d : U.card ≤ ∑ i, (A i).card := card_biUnion_le
    have e : (S.card : ℝ) ≤ ((S \ U).card : ℝ) + ∑ i, ((A i).card : ℝ) := by
      exact_mod_cast c.trans (Nat.add_le_add_left d _)
    refine e.trans (add_le_add le_rfl ?_)
    simpa using sum_le_sum (s := univ) (fun i _ => size i)

/-- Packing estimate in one signed cap. No linearity assumption on the functions. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : (Fin n → Bool) → ℝ), IsProbDist D →
    ∀ (T : Finset ((Fin n → Bool) → ℝ)) (h : (Fin n → Bool) → ℝ) (u : ℝ),
      0 < u → corr D h h ≤ 1 →
      (∀ f ∈ T, corr D f f ≤ 1) →
      (∀ f ∈ T, ∀ g ∈ T, f ≠ g → corr D f g ≤ u^2 / 2) →
      (∀ f ∈ T, u ≤ corr D f h) →
      (T.card : ℝ) ≤ 2 / u^2

/-- It suffices to control the families left in narrow slabs. The width k
of conjunctions is a single constant of our choice. Scores need only have
the right weak sign on the support, with no sparsity constraint on the score. -/
def H2 : Prop :=
  ∃ (k : ℕ) (a b C : ℝ), 1 ≤ k ∧ 2 ≤ a ∧ 0 < b ∧ 0 < C ∧
    ∀ n : ℕ, 2 ≤ n →
    ∀ r : ℕ, 1 ≤ r → r ≤ n →
    ∀ D : (Fin n → Bool) → ℝ, IsProbDist D →
    ∀ T : Finset ((Fin n → Bool) → ℝ),
      let F (i : Fin k → Option (Fin n × Bool)) (x : Fin n → Bool) : ℝ :=
        if ∀ j, ∀ e : Fin n × Bool, i j = some e → x e.1 = e.2 then 1 else 0
      (∀ f ∈ T, IsSparseHalfspace r f) →
      (∀ f ∈ T, ∀ g ∈ T, f ≠ g →
        |corr D f g| ≤ 1 / (C * ((r : ℝ) * Real.log (n : ℝ)) ^ a)) →
      (∀ f ∈ T, ∀ i, |corr D f (F i)| ≤ 1 / (4 * (r : ℝ))) →
      (∀ f ∈ T, ∀ (w : (Fin k → Option (Fin n × Bool)) → ℝ) (q : (Fin n → Bool) → ℝ),
        (∀ x, q x = ∑ i, w i * F i x) →
        (∀ x, 0 < D x → 0 ≤ f x * q x) →
        ∑ x, D x * |q x| ≤ 1 / (4 * (r : ℝ)) * ∑ i, |w i|) →
      (T.card : ℝ) ≤ C * (n : ℝ) ^ b

theorem main : H1 → H2 → type_of% @OMA.S_g_sq_sparse_halfspaces.main := by
  intro cap hard
  obtain ⟨k,a,b,C,_,ha,hb,hc,bound⟩ := hard
  let L : ℝ := C + 64 * 3^k + 32 * 2^a
  let B : ℝ := max b ((k+2 : ℕ) : ℝ)
  have hl : 32 * 2^a ≤ L := by
    unfold L
    exact le_add_of_nonneg_left (by positivity)
  have large : C + 64 * 3^k ≤ L := le_add_of_nonneg_right (by positivity)
  have cl : C ≤ L := le_trans (le_add_of_nonneg_right (by positivity)) large
  refine ⟨a,B,L,by linarith,hb.trans_le (le_max_left _ _),hc.trans_le cl,?_⟩
  intro n hn r hr rn D hD S sparse pair
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by linarith
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have lp : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have rp : 0 < (r : ℝ) := by linarith
  let u := 1 / (4 * (r : ℝ))
  let F (i : Fin k → Option (Fin n × Bool)) (x : Fin n → Bool) : ℝ :=
        if ∀ j, ∀ e : Fin n × Bool, i j = some e → x e.1 = e.2 then 1 else 0
  have test (i) (x) : F i x = 0 ∨ F i x = 1 := by unfold F; split <;> simp
  have norm (f) (hf : f ∈ S) : corr D f f ≤ 1 := by
    apply unitTest hD
    intro x
    rcases signs (sparse f hf) x with h|h <;> simp [h]
  have p (f) (hf : f ∈ S) (g) (hg : g ∈ S) (ne : f ≠ g) : corr D f g ≤ u^2 / 2 :=
    (le_abs_self _).trans ((pair f hf g hg ne).trans (tolerance r n a L r1 n2 ha hl))
  have localBound (T : Finset ((Fin n → Bool) → ℝ)) (sub : T ⊆ S) (h) (hh : corr D h h ≤ 1)
      (agree : ∀ f ∈ T, u ≤ corr D f h) : (T.card : ℝ) ≤ 2 / u^2 :=
    cap n D hD T h u (by unfold u; positivity) hh (fun f hf => norm f (sub hf))
      (fun f hf g hg => p f (sub hf) g (sub hg)) agree
  obtain ⟨T,ts,low,size⟩ := trim D hD S F test u localBound
  have t : (T.card : ℝ) ≤ C * (n : ℝ)^b := by
    refine bound n hn r hr rn D hD T (fun f hf => sparse f (ts hf)) ?_ low ?_
    · intro f hf g hg ne
      refine (pair f (ts hf) g (ts hg) ne).trans ?_
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right cl (by positivity)
    · intro f hf
      exact narrow hD (sparse f (ts hf)) F u (low f hf)
  calc
    _ ≤ _ := size
    _ ≤ C * (n : ℝ)^B + 64 * 3^k * (n : ℝ)^B :=
      add_le_add (t.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le n1 (le_max_left _ _)) hc.le))
        ((cost n r k hn hr rn).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le n1 (le_max_right _ _)) (by positivity)))
    _ ≤ L * (n : ℝ)^B := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right large (by positivity)

end OMA.R_g_sq_sparse_halfspaces_R1
