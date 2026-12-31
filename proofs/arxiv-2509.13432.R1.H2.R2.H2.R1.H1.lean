import OMAReductions.R_arxiv_2509_13432_R1_H2_R2_H2_R1

/-!
For each offset t choose a linear part L(t), using the given linear
parts on their displacement cosets and the identity elsewhere.
At a fixed point x the displacement L(t)x + t - x still has linear
part L(t). Equal displacements therefore force equal offsets. By
finiteness this gives a bijection, which we realize by positive words.
-/

open OMA.S_arxiv_2509_13432
open OMA.R_arxiv_2509_13432_R1_H2_R2

private theorem word_of_mem {n : ℕ} (F : Fin 2 → Equiv.Perm (Fin n))
    {p : Equiv.Perm (Fin n)} (hp : p ∈ Subgroup.closure (Set.range F)) :
    ∃ w, ∀ v, endpoint F w v = p v := by
  change p ∈ (Subgroup.closure (Set.range F)).toSubmonoid at hp
  rw [Subgroup.closure_toSubmonoid_of_finite] at hp
  induction hp using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact ⟨[i], fun _ => rfl⟩
  | one => exact ⟨[], fun _ => rfl⟩
  | mul g h _ _ hg hh =>
    obtain ⟨a, ha⟩ := hg
    obtain ⟨b, hb⟩ := hh
    refine ⟨a ++ b, fun v => ?_⟩
    rw [append136, ha, hb, Equiv.Perm.mul_apply]

private def shifts {A : Type} [AddCommGroup A] (f : A ≃+ A) (a : A) : Set A :=
  Set.range fun x => f x + a - x

private lemma stable {A : Type} [AddCommGroup A] (f : A ≃+ A) (a x t : A)
    (ht : t ∈ shifts f a) : f x + t - x ∈ shifts f a := by
  obtain ⟨y, rfl⟩ := ht
  exact ⟨x + y, by simp only [map_add]; abel⟩

theorem OMA.solution : OMA.R_arxiv_2509_13432_R1_H2_R2_H2_R1.H1 := by
  classical
  intro n _ F h₀ h₁ hne chart
  obtain ⟨A, I, e, f, g, a, b, trans, hf, hg, compat⟩ := chart
  let _ : Fintype A := Fintype.ofEquiv (Fin n) e
  let L (t : A) : A ≃+ A :=
    if t ∈ shifts f a then f else if t ∈ shifts g b then g else AddEquiv.refl A
  have left (t : A) (ht : t ∈ shifts f a) : L t = f := if_pos ht
  have right (t : A) (ht : t ∈ shifts g b) : L t = g := by
    by_cases h : t ∈ shifts f a
    · rw [left t h]
      exact compat.resolve_right (fun hd => Set.disjoint_left.mp hd h ht)
    · simp [L, h, ht]
  have outside (t : A) (h : t ∉ shifts f a) (h' : t ∉ shifts g b) :
      L t = AddEquiv.refl A := by simp [L, h, h']
  have preserve (x t : A) : L (L t x + t - x) = L t := by
    by_cases h : t ∈ shifts f a
    · rw [left t h]
      exact left _ (stable f a x t h)
    by_cases h' : t ∈ shifts g b
    · rw [right t h']
      exact right _ (stable g b x t h')
    · rw [outside t h h', AddEquiv.refl_apply, add_sub_cancel_left]
      exact outside t h h'
  have bij (x : A) : Function.Bijective (fun t => L t x + t) := by
    have inj : Function.Injective (fun t => L t x + t) := by
      intro s t h
      change L s x + s = L t x + t at h
      have eq : L s = L t := by rw [← preserve x s, h, preserve]
      rw [eq] at h
      exact add_left_cancel h
    exact ⟨inj, Finite.surjective_of_injective inj⟩
  have atZero : L 0 = AddEquiv.refl A := by
    apply outside
    · rintro ⟨x, hx⟩
      apply h₀ (e.symm x)
      apply e.injective
      rw [hf, e.apply_symm_apply]
      exact sub_eq_zero.mp hx
    · rintro ⟨x, hx⟩
      apply h₁ (e.symm x)
      apply e.injective
      rw [hg, e.apply_symm_apply]
      exact sub_eq_zero.mp hx
  have atA : L a = f := left _ ⟨0, by simp⟩
  have atB : L b = g := right _ ⟨0, by simp⟩
  have az : a ≠ 0 := by
    intro h
    apply h₀ (e.symm 0)
    apply e.injective
    rw [hf, e.apply_symm_apply, map_zero, h, zero_add]
  have bz : b ≠ 0 := by
    intro h
    apply h₁ (e.symm 0)
    apply e.injective
    rw [hg, e.apply_symm_apply, map_zero, h, zero_add]
  have ba : b ≠ a := by
    intro h
    apply hne (e.symm 0)
    apply e.injective
    rw [hf, hg, e.apply_symm_apply, map_zero, map_zero, h]
  have translate (t : A) : ∃ w : List (Fin 2), ∀ v, e (endpoint F w v) = e v + t := by
    obtain ⟨w, hw⟩ := word_of_mem F (trans t)
    refine ⟨w, fun v => ?_⟩
    rw [hw, Equiv.permCongr_apply, Equiv.apply_symm_apply]
    rfl
  have realize (t : A) : ∃ w : List (Fin 2), ∀ v, e (endpoint F w v) = L t (e v) + t := by
    by_cases h : t ∈ shifts f a
    · obtain ⟨w, hw⟩ := translate (t - a)
      refine ⟨w ++ [0], fun v => ?_⟩
      rw [append136, hw, show endpoint F [0] v = F 0 v from rfl, hf, left t h]
      abel
    by_cases h' : t ∈ shifts g b
    · obtain ⟨w, hw⟩ := translate (t - b)
      refine ⟨w ++ [1], fun v => ?_⟩
      rw [append136, hw, show endpoint F [1] v = F 1 v from rfl, hg, right t h']
      abel
    · rw [outside t h h']
      exact translate t
  choose rep hrep using realize
  let word (t : A) : List (Fin 2) :=
    if t = 0 then [] else if t = a then [0] else if t = b then [1] else rep t
  have empty : word 0 = [] := if_pos rfl
  have first : word a = [0] := by simp [word, az]
  have second : word b = [1] := by simp [word, bz, ba]
  have evalWord (t : A) (v : Fin n) : e (endpoint F (word t) v) = L t (e v) + t := by
    by_cases hz : t = 0
    · rw [hz, empty, atZero, AddEquiv.refl_apply, add_zero]
      rfl
    by_cases ha : t = a
    · rw [ha, first, atA]
      exact hf v
    by_cases hb : t = b
    · rw [hb, second, atB]
      exact hg v
    · simpa only [word, if_neg hz, if_neg ha, if_neg hb] using hrep t v
  refine ⟨Finset.univ.image word, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, empty⟩, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, first⟩
    · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, second⟩
  · intro v u
    obtain ⟨t, ht⟩ := (bij (e v)).2 (e u)
    refine ⟨word t, ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · apply e.injective
      rw [evalWord]
      exact ht
    · rintro w ⟨hw, he⟩
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hw
      apply congrArg word
      apply (bij (e v)).1
      exact (evalWord s v).symm.trans ((congrArg e he).trans ht.symm)
