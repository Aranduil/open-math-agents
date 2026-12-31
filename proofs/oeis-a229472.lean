import OMAStatements.S_oeis_a229472
import Mathlib

-- Source: https://oeis.org/A229472
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/39827
-- The result was first settled in writing by Adrian Perez Fontelles and Gaspard Moulinier (OEIS-Settled collection, September 2026); this is an independent Lean formalization.

namespace OMA.Helpers_a229472
open OMA.S_oeis_a229472 Finset

/-- sequences -/
def RGS {n : ℕ} (s : Fin n → Fin 4) : Prop := ∀ i, ∀ u : Fin 4, u < s i → ∃ i', i' < i ∧ s i' = u

instance {n : ℕ} (s : Fin n → Fin 4) : Decidable (RGS s) := by unfold RGS; infer_instance

def defects {n : ℕ} (s : Fin (n + 1) → Fin 4) : ℕ :=
  (univ.filter (fun i : Fin n => s i.castSucc = s i.succ)).card

def toSeq {n : ℕ} (x : Fin n → Fin 1 → Fin 4) : Fin n → Fin 4 := fun i => x i 0

lemma rmn_iff {n : ℕ} (x : Fin n → Fin 1 → Fin 4) : RowMajorNew x ↔ RGS (toSeq x) := by
  unfold RowMajorNew RGS toSeq
  have h0 : ∀ j : Fin 1, j = 0 := fun j => Subsingleton.elim _ _
  constructor
  · intro h i u hu
    obtain ⟨i', j', hij, he⟩ := h i 0 u hu
    rw [h0 j'] at he
    rcases hij with h1 | ⟨_, h2⟩
    · exact ⟨i', h1, he⟩
    · exact absurd h2 (by rw [h0 j']; exact lt_irrefl _)
  · intro h i j u hu
    rw [h0 j] at hu
    obtain ⟨i', h1, he⟩ := h i u hu
    exact ⟨i', 0, Or.inl h1, he⟩

lemma mistakes_eq {n : ℕ} (x : Fin (n + 1) → Fin 1 → Fin 4) : mistakes x = defects (toSeq x) := by
  unfold mistakes defects toSeq
  have h0 : ∀ j : Fin 1, j = 0 := fun j => Subsingleton.elim _ _
  symm
  apply Finset.card_bij (fun (i : Fin n) _ => ((i.castSucc, (0 : Fin 1)), (i.succ, (0 : Fin 1))))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨Or.inr (Or.inl ⟨by simp, trivial⟩), hi⟩
  · intro i _ i' _ h
    simp only [Prod.mk.injEq] at h
    exact Fin.castSucc_injective _ h.1.1
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨hc, he⟩ := h
    rw [h0 p2, h0 q2] at hc he
    rcases hc with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h3⟩
    · exact absurd h2 (by simp)
    · have hp : p1.val < n := by omega
      refine ⟨⟨p1.val, hp⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have e1 : (⟨p1.val, hp⟩ : Fin n).castSucc = p1 := Fin.ext rfl
        have e2 : (⟨p1.val, hp⟩ : Fin n).succ = q1 := Fin.ext (by simp; omega)
        rw [e1, e2]; exact he
      · simp only [Prod.mk.injEq, h0 p2, h0 q2, and_true]
        exact ⟨Fin.ext rfl, Fin.ext (by simp; omega)⟩
    · exact absurd h3 (by simp)

def mx {n : ℕ} (s : Fin (n + 1) → Fin 4) : ℕ := univ.sup (fun i => (s i).val)

lemma le_mx {n : ℕ} (s : Fin (n + 1) → Fin 4) (i : Fin (n + 1)) : (s i).val ≤ mx s :=
  Finset.le_sup (f := fun i => (s i).val) (Finset.mem_univ i)

lemma mx_lt {n : ℕ} (s : Fin (n + 1) → Fin 4) : mx s < 4 := by
  unfold mx
  apply Nat.lt_of_le_of_lt (Finset.sup_le (fun i _ => Nat.le_of_lt_succ (s i).isLt)) (by norm_num)

lemma exists_mx {n : ℕ} (s : Fin (n + 1) → Fin 4) : ∃ i, (s i).val = mx s := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image univ (fun i => (s i).val) univ_nonempty
  refine ⟨i, le_antisymm (le_mx s i) (Finset.sup_le fun j _ => hi j (mem_univ j))⟩

lemma occurs {n : ℕ} (s : Fin (n + 1) → Fin 4) (h : RGS s) (u : Fin 4) (hu : u.val ≤ mx s) :
    ∃ j, s j = u := by
  obtain ⟨i, hi⟩ := exists_mx s
  rcases Nat.lt_or_ge u.val (mx s) with h1 | h1
  · obtain ⟨j, _, hj⟩ := h i u (by rw [Fin.lt_def, hi]; exact h1)
    exact ⟨j, hj⟩
  · exact ⟨i, Fin.ext (by omega)⟩

lemma snoc_cast {n : ℕ} (s : Fin (n + 1) → Fin 4) (c : Fin 4) (i : Fin (n + 1)) :
    (Fin.snoc s c : Fin (n + 2) → Fin 4) i.castSucc = s i := Fin.snoc_castSucc (α := fun _ => Fin 4) ..

lemma snoc_last {n : ℕ} (s : Fin (n + 1) → Fin 4) (c : Fin 4) :
    (Fin.snoc s c : Fin (n + 2) → Fin 4) (Fin.last (n + 1)) = c := Fin.snoc_last (α := fun _ => Fin 4) ..

lemma mx_snoc {n : ℕ} (s : Fin (n + 1) → Fin 4) (c : Fin 4) :
    mx (Fin.snoc s c : Fin (n + 2) → Fin 4) = max (mx s) c.val := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [snoc_last]; exact le_max_right _ _
    · rw [snoc_cast]; exact le_trans (le_mx s j) (le_max_left _ _)
  · apply max_le
    · apply Finset.sup_le; intro j _
      have := le_mx (Fin.snoc s c : Fin (n + 2) → Fin 4) j.castSucc
      rwa [snoc_cast] at this
    · have := le_mx (Fin.snoc s c : Fin (n + 2) → Fin 4) (Fin.last _)
      rwa [snoc_last] at this

lemma rgs_snoc {n : ℕ} (s : Fin (n + 1) → Fin 4) (c : Fin 4) :
    RGS (Fin.snoc s c : Fin (n + 2) → Fin 4) ↔ RGS s ∧ c.val ≤ mx s + 1 := by
  constructor
  · intro h
    have hs : RGS s := by
      intro i u hu
      have := h i.castSucc u (by rwa [snoc_cast])
      obtain ⟨i', hi', he⟩ := this
      have hi'' : i'.val < n + 1 := by rw [Fin.lt_def] at hi'; simp at hi'; omega
      refine ⟨⟨i'.val, hi''⟩, by rw [Fin.lt_def] at hi' ⊢; simpa using hi', ?_⟩
      have e : (⟨i'.val, hi''⟩ : Fin (n + 1)).castSucc = i' := Fin.ext rfl
      rw [← e, snoc_cast] at he; exact he
    refine ⟨hs, ?_⟩
    by_contra hc
    have hm := mx_lt s
    obtain ⟨i', hi', he⟩ := h (Fin.last _) ⟨mx s + 1, by omega⟩ (by
      rw [snoc_last, Fin.lt_def]; simp only; omega)
    have hi'' : i'.val < n + 1 := by rw [Fin.lt_def] at hi'; simp at hi'; omega
    have e : (⟨i'.val, hi''⟩ : Fin (n + 1)).castSucc = i' := Fin.ext rfl
    rw [← e, snoc_cast] at he
    have := le_mx s ⟨i'.val, hi''⟩
    rw [he] at this; simp at this
  · rintro ⟨hs, hc⟩ i u hu
    refine Fin.lastCases ?_ (fun j hu => ?_) i hu
    · intro hu
      rw [snoc_last] at hu
      obtain ⟨j, hj⟩ := occurs s hs u (by rw [Fin.lt_def] at hu; omega)
      exact ⟨j.castSucc, Fin.castSucc_lt_last j, by rw [snoc_cast]; exact hj⟩
    · rw [snoc_cast] at hu
      obtain ⟨j', hj', he⟩ := hs j u hu
      exact ⟨j'.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj', by rw [snoc_cast]; exact he⟩

lemma defects_snoc {n : ℕ} (s : Fin (n + 1) → Fin 4) (c : Fin 4) :
    defects (Fin.snoc s c : Fin (n + 2) → Fin 4) = defects s + if s (Fin.last n) = c then 1 else 0 := by
  unfold defects
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [snoc_cast, Fin.succ_castSucc, snoc_cast]
  · rw [Fin.succ_last, snoc_last]
    have : (Fin.last n).castSucc = Fin.castSucc (Fin.last n) := rfl
    rw [snoc_cast]

def snocEquiv (n : ℕ) : (Fin (n + 1) → Fin 4) × Fin 4 ≃ (Fin (n + 2) → Fin 4) where
  toFun sc := Fin.snoc sc.1 sc.2
  invFun t := (Fin.init t, t (Fin.last _))
  left_inv sc := by
    obtain ⟨s, c⟩ := sc
    simp only [Fin.init_snoc, Fin.snoc_last]
  right_inv t := by simp only [Fin.snoc_init_self]

lemma sum_snoc {n : ℕ} (G : (Fin (n + 2) → Fin 4) → ℚ) :
    ∑ t, G t = ∑ s : Fin (n + 1) → Fin 4, ∑ c : Fin 4, G (Fin.snoc s c) := by
  rw [← (snocEquiv n).sum_comp, Fintype.sum_prod_type]; rfl


/-- Number of ways to append k colours without another mistake when
the colours through m have appeared. For m ≥ 2 there are always three
choices other than the current colour. -/
private def proper (k m : ℕ) : ℚ :=
  if m = 0 then if k = 0 then 1 else (1 + 3^(k-1))/2
  else if m = 1 then (1 + 3^k)/2 else 3^k

private theorem properStep (k m : ℕ) (hm : m < 4) :
    proper (k+1) m = m * proper k m + if m < 3 then proper k (m+1) else 0 := by
  interval_cases m <;> simp [proper, pow_succ] <;> ring

/-- If no mistake has occurred, choose one of the k new links on which
to repeat the current colour and fill the other k−1 links properly. -/
private def weight (k m d : ℕ) : ℚ :=
  if d = 0 then k * proper (k-1) m else if d = 1 then proper k m else 0

private theorem weightStep (k m d : ℕ) (hm : m < 4) :
    weight (k+1) m d = weight k m (d+1) + m * weight k m d +
      if m < 3 then weight k (m+1) d else 0 := by
  rcases d with _|_|d
  · cases k with
    | zero => simp [weight]
    | succ k =>
      simp [weight, properStep k m hm]
      split <;> ring
  · simpa [weight] using properStep k m hm
  · simp [weight]

private theorem choices (m : ℕ) (v : Fin 4) (hm : m < 4) (hv : v.val ≤ m)
    (g : ℕ → ℕ → ℚ) (d : ℕ) :
    (∑ c : Fin 4, if c.val ≤ m+1 then
      g (max m c.val) (d + if v = c then 1 else 0) else 0) =
      g m (d+1) + m * g m d + if m < 3 then g (m+1) d else 0 := by
  interval_cases m <;> fin_cases v <;> simp +decide at hv <;>
    simp +decide [Fin.sum_univ_succ] <;> ring

/-- Split a word into a nonempty prefix and a suffix of length k. -/
private def total (k n : ℕ) : ℚ :=
  ∑ s : Fin (n+1) → Fin 4, if RGS s then weight k (mx s) (defects s) else 0

private theorem shift (k n : ℕ) : total k (n+1) = total (k+1) n := by
  unfold total
  rw [sum_snoc]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : RGS s
  · simp only [rgs_snoc, mx_snoc, defects_snoc, hs, true_and, if_true]
    exact (choices _ _ (mx_lt s) (le_mx s (Fin.last n)) (weight k) _).trans
      (weightStep k _ _ (mx_lt s)).symm
  · simp [rgs_snoc, hs]

private theorem compress (k n : ℕ) : total k n = weight (k+n) 0 0 := by
  induction n generalizing k with
  | zero =>
    unfold total
    rw [sum_eq_single (fun _ => 0)]
    · have h : RGS (fun _ : Fin 1 => (0 : Fin 4)) := by decide
      have a : mx (fun _ : Fin 1 => (0 : Fin 4)) = 0 := by decide
      have b : defects (fun _ : Fin 1 => (0 : Fin 4)) = 0 := by decide
      rw [if_pos h, a, b, Nat.add_zero]
    · intro s _ h
      rw [if_neg]
      intro hs
      apply h
      funext i
      by_contra hn
      obtain ⟨j,hj,_⟩ := hs i 0 (by omega)
      omega
    · simp
  | succ n ih => rw [shift, ih, show k+1+n=k+(n+1) by omega]

private theorem count (n : ℕ) : (a (n + 1) : ℚ) = weight n 0 0 := by
  have h1 : a (n + 1) = ((univ : Finset (Fin (n + 1) → Fin 4)).filter (fun s => defects s = 1 ∧ RGS s)).card := by
    unfold a
    apply Finset.card_equiv (Equiv.arrowCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) (Fin 4)))
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have e : (Equiv.arrowCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) (Fin 4))) x = toSeq x := by
      funext i; simp [toSeq, Equiv.arrowCongr_apply]
    rw [e, mistakes_eq, rmn_iff]
  have h := compress 0 n
  rw [zero_add] at h
  rw [h1, Finset.card_filter, ← h]
  simp only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, total]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : RGS s
  · rcases defects s with _|_|d <;> simp [h,weight,proper]
  · simp [h]

private theorem closed (n : ℕ) (hn : 2 < n) :
    (a n : ℚ) = (27 + 3^n) * (n-1) / 54 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  rw [count (k+2)]
  simp [weight,proper,pow_succ]
  ring

end OMA.Helpers_a229472

open PowerSeries OMA.S_oeis_a229472 OMA.Helpers_a229472 in
theorem OMA.solution : type_of% @OMA.S_oeis_a229472.main := by
  refine ⟨?_, closed⟩
  have v1 : (a 1 : ℚ) = 0 := by rw [count 0]; norm_num [weight]
  have v2 : (a 2 : ℚ) = 1 := by rw [count 1]; norm_num [weight, proper]
  ring_nf
  ext (_|_|_|_|_|_|_|k) <;>
    simp (disch := omega) [← map_ofNat PowerSeries.C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow,
      v1, v2, closed] <;> try norm_num
  simp [pow_succ]
  ring
