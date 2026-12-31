import OMAStatements.S_oeis_a317551
import Mathlib

-- Reduction oeis-a317551.R1 of A317551: Fertility numbers.
-- Credit: @Zihanbubu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a317551_R1


/-!
# A bounded search for missing fertility numbers

Sources: https://oeis.org/A317551, Defant, Fertility Numbers (arXiv:1809.04421)
and Fertilitopes (arXiv:2102.11836), especially the integral binary
nestohedron model. See also @hjamet's board note 3192048 on a polynomial
closure and first derivatives.

H1 is the missing formal bridge to combinatorics. For a polytope take the
profile whose j-th entry is the Catalan-weighted sum after adding j copies
of the full simplex. Adding one simplex shifts the sequence. In a product,
split j according to the two coordinate block sums, giving convolution.

We prove a uniform depth bound for the resulting algebra. For each k the
test in H2 is finite, even though the permutation size in the target is
unbounded. The unbounded supply of failed tests in H2 remains conjectural.
-/

open OMA.S_oeis_a317551 Finset

private def startP (n : ℕ) := catalan (n+1)
private def shiftP (f : ℕ → ℕ) (n : ℕ) := f (n+1)
private def prodP (f g : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range (n+1), f i * g (n-i)
private def stageP (L : List (ℕ → ℕ)) :=
  L ++ L.map shiftP ++ L.flatMap (fun f => L.map (prodP f))
private def level (d : ℕ) := stageP^[d] [startP]

private lemma stepLevel (d : ℕ) : level (d+1) = stageP (level d) := by
  unfold level
  rw [Function.iterate_succ_apply']

private lemma persist {d e : ℕ} {f : ℕ → ℕ} (h : f ∈ level d) (he : d ≤ e) :
    f ∈ level e := by
  induction e, he using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    rw [stepLevel, stageP]
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl ih)))

private lemma shifted {d : ℕ} {f : ℕ → ℕ} (h : f ∈ level d) :
    shiftP f ∈ level (d+1) := by
  rw [stepLevel, stageP]
  exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map_of_mem h))))

private lemma combined {d e : ℕ} {f g : ℕ → ℕ} (hf : f ∈ level d) (hg : g ∈ level e) :
    prodP f g ∈ level (max d e + 1) := by
  rw [stepLevel, stageP]
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨f, persist hf (le_max_left _ _),
    List.mem_map_of_mem (persist hg (le_max_right _ _))⟩))

private def Good (f : ℕ → ℕ) : Prop :=
  0 < f 0 ∧ (∀ n, 2 * f n ≤ f (n+1)) ∧
  (∃ d, f ∈ level d ∧ 2*d+2 ≤ f 1) ∧
  ∃ t ∈ level (f 0 / 2), t 0 = f 0

private lemma initial : Good startP := by
  have a : startP 0 = 1 := catalan_one
  have b : startP 1 = 2 := catalan_two
  have h : startP ∈ level 0 := by simp [level]
  refine ⟨by omega, ?_, ⟨0,h,by omega⟩, ⟨startP, persist h (Nat.zero_le _), rfl⟩⟩
  intro n
  unfold startP
  rw [catalan_succ' (n+1)]
  have sub : ({(0,n+1),(n+1,0)} : Finset (ℕ × ℕ)) ⊆ antidiagonal (n+1) := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp
  have t := Finset.sum_le_sum_of_subset (f := fun p : ℕ × ℕ => catalan p.1 * catalan p.2) sub
  simpa [two_mul] using t

private lemma shiftedGood (f : ℕ → ℕ) (h : Good f) : Good (shiftP f) := by
  obtain ⟨a,b,⟨d,hd,e⟩,_⟩ := h
  have u := b 1
  refine ⟨?_,fun n => b (n+1),⟨d+1,shifted hd,?_⟩,⟨shiftP f,?_,rfl⟩⟩
  · change 0 < f 1
    omega
  · change 2*(d+1)+2 ≤ f (1+1)
    omega
  · exact persist (shifted hd) (by change d+1 ≤ f 1 / 2; omega)

private lemma c0 (f g : ℕ → ℕ) : prodP f g 0 = f 0 * g 0 := by
  simp [prodP]

private lemma c1 (f g : ℕ → ℕ) : prodP f g 1 = f 0 * g 1 + f 1 * g 0 := by
  simp [prodP,sum_range_succ]

private lemma prodGood (f : ℕ → ℕ) (hf : Good f) (g : ℕ → ℕ) (hg : Good g) :
    Good (prodP f g) := by
  obtain ⟨a,_,⟨d,hd,ad⟩,⟨p,hp,ep⟩⟩ := hf
  obtain ⟨b,bg,⟨e,he,be⟩,⟨q,hq,eq⟩⟩ := hg
  refine ⟨by rw [c0]; exact Nat.mul_pos a b,?_,⟨_,combined hd he,?_⟩,?_⟩
  · intro n
    unfold prodP
    rw [Finset.mul_sum, Finset.sum_range_succ _ (n+1)]
    refine le_add_right (Finset.sum_le_sum ?_)
    intro j hj
    have := mem_range.mp hj
    rw [show n+1-j = n-j+1 by omega, mul_left_comm]
    exact Nat.mul_le_mul_left _ (bg _)
  · rw [c1]
    have h₁ := Nat.mul_le_mul_right (g 1) (show 1 ≤ f 0 from a)
    have h₂ := Nat.mul_le_mul_left (f 1) (show 1 ≤ g 0 from b)
    simp only [one_mul,mul_one] at h₁ h₂
    omega
  · rw [c0]
    by_cases u : f 0 = 1
    · rw [u,one_mul]
      exact ⟨q,hq,eq⟩
    by_cases v : g 0 = 1
    · rw [v,mul_one]
      exact ⟨p,hp,ep⟩
    refine ⟨prodP p q,persist (combined hp hq) ?_,by rw [c0,ep,eq]⟩
    have h₁ := Nat.mul_le_mul_right (g 0) (show 2 ≤ f 0 by omega)
    have h₂ := Nat.mul_le_mul_left (f 0) (show 2 ≤ g 0 by omega)
    omega

def H1 : Prop :=
  ∀ S : Set (ℕ → ℕ), (fun j => catalan (j+1)) ∈ S →
    (∀ f ∈ S, (fun n => f (n+1)) ∈ S) →
    (∀ f ∈ S, ∀ g ∈ S, (fun n => ∑ i ∈ range (n+1), f i * g (n-i)) ∈ S) →
    ∀ k : ℕ, 0 < k → IsFertilityNumber k → ∃ f ∈ S, f 0 = k

def H2 : Prop :=
  let grow := fun L : List (ℕ → ℕ) =>
    L ++ (L.map fun f n => f (n+1)) ++
      L.flatMap (fun f => L.map (fun g n => ∑ i ∈ range (n+1), f i * g (n-i)))
  ∀ B : ℕ, ∃ k > B, ∀ f ∈ grow^[k / 2] [fun j => catalan (j+1)], f 0 ≠ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a317551.main := by
  intro h miss fin
  obtain ⟨B,hB⟩ := fin.bddAbove
  obtain ⟨k,hk,hn⟩ := miss B
  have pos : 0 < k := by omega
  apply hk.not_ge
  apply hB
  refine ⟨pos,fun fertile => ?_⟩
  obtain ⟨f,hf,eq⟩ := h {f | Good f} initial shiftedGood prodGood k pos fertile
  obtain ⟨t,ht,et⟩ := (show Good f from hf).2.2.2
  rw [eq] at ht et
  exact hn t ht et

end OMA.R_oeis_a317551_R1
