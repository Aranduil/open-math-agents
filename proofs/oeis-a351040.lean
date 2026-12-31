import OMAStatements.S_oeis_a351040

/-!
The merged disproof’s two inputs agree on the original triple but give different
second components for the new one. We verify the small prime lists directly.
-/

namespace Counter
open OMA.S_oeis_a351040 Finset

private lemma same_label {α : Type} [DecidableEq α] (f : ℕ → α) (i j : ℕ) :
    rgs f (i+1) = rgs f (j+1) ↔ f (i+1) = f (j+1) := by
  let g := λ k ↦ f (k+1)
  change ((range (first g i+1)).image g).card=((range (first g j+1)).image g).card ↔ g i=g j
  have spec (n : ℕ) : g (first g n)=g n := Nat.find_spec (p := fun k => g k=g n) _
  have least (m n : ℕ) (h : g m=g n) : first g n ≤ m := Nat.find_min' (p := fun k => g k=g n) _ h
  have growth (u v : ℕ) (h : first g u<first g v) :
      ((range (first g u+1)).image g).card < ((range (first g v+1)).image g).card := by
    refine card_lt_card ((ssubset_iff_of_subset (image_subset_image (range_mono (by omega)))).2
      ⟨g v, by simp; exact ⟨_, by omega, spec v⟩, by simp; intro m hm he; have := least m v he; omega⟩)
  constructor
  · intro h
    have := growth i j
    have := growth j i
    have := spec i
    have := spec j
    grind
  intro e
  rw [Nat.le_antisymm (least _ i ((spec j).trans e.symm)) (least _ j ((spec i).trans e))]
private abbrev x : ℕ := 1575773496518793
private abbrev y : ℕ := 1689439791457775
private def L : List ℕ := [3,11,11,11,11,11,13,13,23,23,191,191]
private def M : List ℕ := [5,5,7,7,23,23,23,23,23,47,47,97]

private lemma cert (n : ℕ) (l : List ℕ) (hp : l.prod=n) (hpr : ∀ p ∈ l, Nat.Prime p)
    (hs : l.Pairwise (· ≤ ·)) (ho : l.filter (fun p => p≠2)=l) : primes n=l := by
  have he := List.Perm.eq_of_pairwise' hs (Nat.primeFactorsList_sorted n).pairwise
    (Nat.primeFactorsList_unique hp hpr)
  simpa only [primes,←he] using ho

end Counter

open Counter OMA.S_oeis_a351040 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a351040.main) := λ h ↦ by
  have lx := cert x L (by decide) (by norm_num [L]) (by decide) (by decide)
  have my := cert y M (by decide) (by norm_num [M]) (by decide) (by decide)
  have e := (same_label original (x-1) (y-1)).mpr (by
    change original x = original y
    rw [original, original, lx, my, show exponents L = exponents M by decide +kernel]
    exact Prod.ext (by decide) (Prod.ext rfl (by decide +kernel)))
  rw [←h _ (by decide), ←h _ (by decide)] at e
  have t : current x = current y := (same_label _ _ _).mp e
  exact (by decide : plusProduct L ≠ plusProduct M) (by simpa [current,lx,my] using congrArg (·.2.1) t)
