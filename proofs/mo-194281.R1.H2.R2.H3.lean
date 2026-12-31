import OMAReductions.R_mo_194281_R1_H2_R2
import Mathlib

-- Problem: mo-194281.R1.H2.R2.H3
-- Credit: @parton69
-- Uses: @TheBeems's relative formulation in #387003, from @EN1AK's split.
-- Source: https://mathoverflow.net/questions/194281

-- The argument below is direct: truncating every coordinate at a large enough level cuts
-- the space into basic boxes which do not split any of finitely many given boxes.
-- The next credits are kept from the earlier version, which instead used @mattdorman's
-- countable refinement and box subtraction, PR #261083.

-- Credit: @mattdorman
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb6fbb7aaab4698a806cdac088590021424c36ad/proofs/mo-194281.R1.H1.lean#L9-L10 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb6fbb7aaab4698a806cdac088590021424c36ad/proofs/mo-194281.R1.H1.lean#L12-L13 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb6fbb7aaab4698a806cdac088590021424c36ad/proofs/mo-194281.R1.H1.lean#L15-L16 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb6fbb7aaab4698a806cdac088590021424c36ad/proofs/mo-194281.R1.H1.lean#L18-L19 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb6fbb7aaab4698a806cdac088590021424c36ad/proofs/mo-194281.R1.H1.lean#L21-L44 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb6fbb7aaab4698a806cdac088590021424c36ad/proofs/mo-194281.R1.H1.lean#L46-L186 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb6fbb7aaab4698a806cdac088590021424c36ad/proofs/mo-194281.R1.H1.lean#L188-L284 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb6fbb7aaab4698a806cdac088590021424c36ad/proofs/mo-194281.R1.H1.lean#L286-L339 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb6fbb7aaab4698a806cdac088590021424c36ad/proofs/mo-194281.R1.H1.lean#L341-L369 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb6fbb7aaab4698a806cdac088590021424c36ad/proofs/mo-194281.R1.H1.lean#L373-L445 (via LTS Wiki)

section

open OMA.S_mo_194281

-- A value below the truncation level is only attained by itself.
private lemma capped {a t : WithTop ℕ} (h : a < t) (z : WithTop ℕ) : min z t = a ↔ z = a :=
  min_eq_iff.trans ⟨fun e => (e.resolve_right fun e => h.ne' e.1).1,
    fun e => Or.inl ⟨e, e ▸ h.le⟩⟩

-- Truncating coordinate i at any level at least k i does not change membership.
private lemma truncate {B : Set (ℕ → WithTop ℕ)} (hB : IsBasicBox B) :
    ∃ k : ℕ → ℕ, ∀ t, k ≤ t → ∀ y : ℕ → WithTop ℕ,
      (fun i => min (y i) (t i : WithTop ℕ)) ∈ B ↔ y ∈ B := by
  obtain ⟨U, hU, rfl⟩ := hB
  have one : ∀ i, ∃ k : ℕ, ∀ t, k ≤ t → ∀ z : WithTop ℕ, min z t ∈ U i ↔ z ∈ U i := by
    intro i
    rcases hU i with ⟨n, h⟩ | ⟨m, h⟩ <;> rw [h]
    · exact ⟨n + 1, fun t ht z => capped (by exact_mod_cast ht) z⟩
    · exact ⟨m, fun t ht z => by simp [ht]⟩
  choose k hk using one
  exact ⟨k, fun t ht y => forall₂_congr fun i _ => hk i _ (ht i) _⟩

-- The fibres of truncation are basic.
private lemma fibre (a : WithTop ℕ) (t : ℕ) : IsBasic {z | min z (t : WithTop ℕ) = min a t} := by
  rcases lt_or_ge a t with h | h
  · rw [min_eq_left h.le]
    obtain ⟨j, rfl⟩ := WithTop.ne_top_iff_exists.mp h.ne_top
    exact Or.inl ⟨j, Set.ext (capped h)⟩
  · exact Or.inr ⟨t, by simp [h]⟩

theorem OMA.solution : OMA.R_mo_194281_R1_H2_R2.H3 := by
  intro S F hS hF bS bF hsub
  obtain ⟨E, hE⟩ := ((hS.image2 hF (· ∩ ·)).insert ∅).exists_eq_range (Set.insert_nonempty _ _)
  have mem (n) : E n ∈ insert ∅ (Set.image2 (· ∩ ·) S F) := hE ▸ Set.mem_range_self n
  have key : ∀ n, ∃ k : ℕ → ℕ, ∀ t, k ≤ t → ∀ y : ℕ → WithTop ℕ,
      (fun i => min (y i) (t i : WithTop ℕ)) ∈ E n ↔ y ∈ E n := by
    intro n
    rcases mem n with h | ⟨P, hP, Q, hQ, h⟩
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨k, hk⟩ := truncate (bS P hP)
      obtain ⟨l, hl⟩ := truncate (bF Q hQ)
      exact ⟨k ⊔ l, fun t ht y => h ▸ and_congr (hk t (le_sup_left.trans ht) y)
        (hl t (le_sup_right.trans ht) y)⟩
  choose k hk using key
  let q n (y : ℕ → WithTop ℕ) i := min (y i) ((Finset.Iic n).sup k i : WithTop ℕ)
  let N x := sInf {n | x ∈ E n}
  let D x := q (N x) ⁻¹' {q (N x) x}
  have ex : ∀ x ∈ ⋃₀ S, x ∈ E (N x) := by
    rintro x ⟨P, hP, hxP⟩
    obtain ⟨Q, hQ, hxQ⟩ := hsub ⟨P, hP, hxP⟩
    obtain ⟨n, hn⟩ : P ∩ Q ∈ Set.range E := hE ▸ Or.inr ⟨P, hP, Q, hQ, rfl⟩
    exact Nat.sInf_mem (s := {n | x ∈ E n}) ⟨n, show x ∈ E n from hn ▸ ⟨hxP, hxQ⟩⟩
  have stable (x y) (h : y ∈ D x) (m) (hm : m ≤ N x) : y ∈ E m ↔ x ∈ E m := by
    have e := hk m _ (Finset.le_sup (f := k) (Finset.mem_Iic.mpr hm))
    rw [← e y, ← e x]
    exact iff_of_eq (congrArg (· ∈ E m) h)
  have same : ∀ x ∈ ⋃₀ S, ∀ y ∈ D x, D y = D x := by
    intro x hx y hy
    have hyE := (stable x y hy _ le_rfl).2 (ex x hx)
    have le : N y ≤ N x := Nat.sInf_le hyE
    have eq : N y = N x := le.antisymm
      (Nat.sInf_le ((stable x y hy _ le).1 (Nat.sInf_mem (s := {n | y ∈ E n}) ⟨_, hyE⟩)))
    simp only [D, eq]
    exact congrArg (q (N x) ⁻¹' {·}) hy
  have inside : ∀ x ∈ ⋃₀ S, ∃ P ∈ S, ∃ Q ∈ F, D x ⊆ P ∩ Q := by
    intro x hx
    rcases mem (N x) with h | ⟨P, hP, Q, hQ, h⟩
    · simpa [h] using ex x hx
    · exact ⟨P, hP, Q, hQ, fun y hy => h.symm.subset ((stable x y hy _ le_rfl).2 (ex x hx))⟩
  refine ⟨D '' ⋃₀ S, ?_, Set.Subset.antisymm ?_ fun x hx => ⟨D x, ⟨x, hx, rfl⟩, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    refine ⟨_, fun i => fibre (x i) ((Finset.Iic (N x)).sup k i), ?_⟩
    ext y
    simp [D, q, funext_iff]
  · rintro y ⟨_, ⟨x, hx, rfl⟩, hy⟩
    obtain ⟨P, hP, _, _, h⟩ := inside x hx
    exact ⟨P, hP, (h hy).1⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, _, Q, hQ, h⟩ := inside x hx
    exact ⟨Q, hQ, fun y hy => (h hy).2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ ne
    exact Set.disjoint_left.mpr fun y h h' => ne ((same x hx y h).symm.trans (same z hz y h'))

end
