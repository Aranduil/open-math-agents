import OMAStatements.S_e_planar_3ec

-- Reduction e-planar-3ec.R1 of Complexity of 3-edge-colourability of planar graphs
-- Credit: @thatoneguy006
-- Statement by @nlhoahiep. Source: TCS-5969 and Goetze, Jungeblut and
-- Ueckerdt, Algorithmica, Question 1.1, doi:10.1007/s00453-025-01350-8.

namespace OMA.R_e_planar_3ec_R1

open OMA.S_e_planar_3ec

/-- Count row weights, reject excess degree with the reserved empty
string, and erase all rows of weight below three. -/
def H1 : Prop :=
  ∃ f : List Bool → List Bool,
    (∃ machine : Turing.TM2ComputableInPolyTime
        (id : List Bool → List Bool) (id : List Bool → List Bool) f,
      ∀ k, Finite (machine.tm.Γ k)) ∧
    ∀ (n : ℕ) (A : Fin n → Fin n → Bool),
      let d := fun i => (Finset.univ.filter fun j => A i j = true).card
      ((∀ i, d i ≤ 3) → f (encode n A) =
        encode n (fun i j => if d i = 3 then A i j else false)) ∧
      (¬ (∀ i, d i ≤ 3) → f (encode n A) = [])

/-- Decide a planar array problem. Nonempty rows are triples, all
one-sided entries point to empty rows. Label the occupied cells with
three symbols, no repeat within a row or a column, and match reciprocal
entries. A direct link imposes equality and a two-edge path imposes
inequality at its shared column. Longer chains impose no relation. -/
def H2 : Prop :=
  ∃ g : List Bool → Bool, PolyTimeBool g ∧ g [] = false ∧
    ∀ (n : ℕ) (M : Fin n → Fin n → Bool),
      (∀ i, M i i = false) →
      (∀ i, (∀ j, M i j = false) ∨
        (Finset.univ.filter fun j => M i j = true).card = 3) →
      (∀ i j k, M i j = true → M j k = true → M j i = true) →
      IsPlanar (fun i j => M i j || M j i) →
      (g (encode n M) = true ↔
        ∃ c : Fin n → Fin n → Fin 3,
          (∀ i j k, M i j = true → M i k = true → j ≠ k → c i j ≠ c i k) ∧
          (∀ i j k, M j i = true → M k i = true → j ≠ k → c j i ≠ c k i) ∧
          ∀ i j, M i j = true → M j i = true → c i j = c j i)

/-- Compose a finite-alphabet string transducer and a one-bit decider. -/
def H3 : Prop :=
  ∀ (f : List Bool → List Bool) (g : List Bool → Bool),
    (∃ machine : Turing.TM2ComputableInPolyTime
        (id : List Bool → List Bool) (id : List Bool → List Bool) f,
      ∀ k, Finite (machine.tm.Γ k)) →
    PolyTimeBool g → PolyTimeBool (g ∘ f)

lemma degree_bound {n : ℕ} {A : Fin n → Fin n → Bool} (h : ThreeEdgeColourable A)
    (i : Fin n) : (Finset.univ.filter fun j => A i j = true).card ≤ 3 := by
  obtain ⟨c, _, hc⟩ := h
  have hcard : (Finset.univ.filter fun j => A i j = true).card ≤
      (Finset.univ : Finset (Fin 3)).card := by
    apply Finset.card_le_card_of_injOn (c i) (fun _ _ => Finset.mem_univ _)
    intro j hj k hk he
    by_contra hne
    exact hc i j k (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2 hne he
  simpa using hcard

-- At each low-degree endpoint there is at most one other edge. We may
-- avoid even the provisional colours of those edges that are still unset.
lemma spare {n : ℕ} {A : Fin n → Fin n → Bool} (c : Fin n → Fin n → Fin 3)
    (u v : Fin n) (huv : A u v = true) (hvu : A v u = true)
    (hu : (Finset.univ.filter fun j => A u j = true).card ≤ 2)
    (hv : (Finset.univ.filter fun j => A v j = true).card ≤ 2) :
    ∃ z : Fin 3, (∀ k, A u k = true → v ≠ k → z ≠ c u k) ∧
      ∀ k, A v k = true → u ≠ k → z ≠ c v k := by
  let N := fun i => Finset.univ.filter fun j => A i j = true
  let U := ((N u).erase v).image (c u)
  let V := ((N v).erase u).image (c v)
  have hU : U.card ≤ 1 := by
    apply Finset.card_image_le.trans
    rw [Finset.card_erase_of_mem (show v ∈ N u by simp [N, huv])]
    change (N u).card ≤ 2 at hu
    omega
  have hV : V.card ≤ 1 := by
    apply Finset.card_image_le.trans
    rw [Finset.card_erase_of_mem (show u ∈ N v by simp [N, hvu])]
    change (N v).card ≤ 2 at hv
    omega
  have hlt : (U ∪ V).card < (Finset.univ : Finset (Fin 3)).card := by
    have := Finset.card_union_le U V
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨z, ?_, ?_⟩
  · intro k hk hne he
    exact hz (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨k, Finset.mem_erase.mpr ⟨hne.symm, by simp [N, hk]⟩, he.symm⟩))
  · intro k hk hne he
    exact hz (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨k, Finset.mem_erase.mpr ⟨hne.symm, by simp [N, hk]⟩, he.symm⟩))

lemma extend_edges {n : ℕ} {A : Fin n → Fin n → Bool} (hs : IsSimple A)
    (branch : Fin n → Prop)
    (low : ∀ i, ¬ branch i → (Finset.univ.filter fun j => A i j = true).card ≤ 2)
    (seed : Fin n → Fin n → Fin 3) (sym : ∀ i j, seed i j = seed j i)
    (ok : ∀ i j k, A i j = true → A i k = true →
      (branch i ∨ branch j) → (branch i ∨ branch k) → j ≠ k → seed i j ≠ seed i k) :
    ThreeEdgeColourable A := by
  classical
  let keep := fun (S : Finset (Fin n × Fin n)) i j =>
    branch i ∨ branch j ∨ (i, j) ∈ S ∨ (j, i) ∈ S
  have fill (S : Finset (Fin n × Fin n)) :
      ∃ c : Fin n → Fin n → Fin 3, (∀ i j, c i j = c j i) ∧
        ∀ i j k, A i j = true → A i k = true →
          keep S i j → keep S i k → j ≠ k → c i j ≠ c i k := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨seed, sym, ?_⟩
      simpa [keep] using ok
    | @insert e S _ ih =>
      obtain ⟨u, v⟩ := e
      obtain ⟨c, cs, cc⟩ := ih
      let hit := fun i j => (i = u ∧ j = v) ∨ (i = v ∧ j = u)
      have cases' (i j) (h : keep (insert (u, v) S) i j) : hit i j ∨ keep S i j := by
        simp only [keep, Finset.mem_insert, Prod.mk.injEq] at h
        unfold hit keep
        tauto
      by_cases good : A u v = true ∧ ¬ branch u ∧ ¬ branch v
      · obtain ⟨ha, hu, hv⟩ := good
        obtain ⟨z, hzu, hzv⟩ := spare c u v ha ((hs.1 v u).trans ha) (low u hu) (low v hv)
        have free (i j k) (h : hit i j) (hk : A i k = true) (hne : j ≠ k) : z ≠ c i k := by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hzu _ hk hne
          · exact hzv _ hk hne
        refine ⟨fun i j => if hit i j then z else c i j, ?_, ?_⟩
        · intro i j
          have he : hit i j ↔ hit j i := by unfold hit; tauto
          simp only [he, cs i j]
        · intro i j k hj hk hj' hk' hne
          by_cases h₁ : hit i j
          · have h₂ : ¬ hit i k := by unfold hit at h₁ ⊢; grind
            simpa only [if_pos h₁, if_neg h₂] using free i j k h₁ hk hne
          · by_cases h₂ : hit i k
            · simpa only [if_neg h₁, if_pos h₂] using (free i k j h₂ hj hne.symm).symm
            · simpa only [if_neg h₁, if_neg h₂] using cc i j k hj hk
                ((cases' i j hj').resolve_left h₁) ((cases' i k hk').resolve_left h₂) hne
      · have old (i j) (ha : A i j = true) (h : keep (insert (u, v) S) i j) : keep S i j := by
          rcases cases' i j h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h'
          · unfold keep
            tauto
          · have := (hs.1 _ _).trans ha
            unfold keep
            tauto
          · exact h'
        exact ⟨c, cs, fun i j k hj hk hj' hk' =>
          cc i j k hj hk (old i j hj hj') (old i k hk hk')⟩
  obtain ⟨c, cs, cc⟩ := fill Finset.univ
  exact ⟨c, cs, fun i j k hj hk => cc i j k hj hk (by simp [keep]) (by simp [keep])⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_e_planar_3ec.main := by
  rintro ⟨f, hf, build⟩ ⟨g, hg, reject, solve⟩ comp
  refine ⟨g ∘ f, comp f g hf hg, ?_⟩
  intro n A hs hplan
  let d := fun i => (Finset.univ.filter fun j => A i j = true).card
  by_cases sub : ∀ i, d i ≤ 3
  · let M := fun i j => if d i = 3 then A i j else false
    have cell (i j) : M i j = true ↔ d i = 3 ∧ A i j = true := by simp [M]
    have diag (i) : M i i = false := by simp [M, hs.2 i]
    have rows (i) : (∀ j, M i j = false) ∨
        (Finset.univ.filter fun j => M i j = true).card = 3 := by
      by_cases hi : d i = 3
      · right
        simpa only [M, if_pos hi] using hi
      · left
        simp [M, hi]
    have recip (i j k) (hi : M i j = true) (hj : M j k = true) : M j i = true :=
      (cell _ _).mpr ⟨((cell _ _).mp hj).1, (hs.1 j i).trans ((cell _ _).mp hi).2⟩
    have incl (i j) (h : (M i j || M j i) = true) : A i j = true := by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact ((cell _ _).mp h).2
      · exact (hs.1 i j).trans ((cell _ _).mp h).2
    have planar : IsPlanar (fun i j => M i j || M j i) := by
      obtain ⟨p, hp, hv, he⟩ := hplan
      exact ⟨p, hp, fun i j k h => hv i j k (incl _ _ h),
        fun i j x y h h' => he i j x y (incl _ _ h) (incl _ _ h')⟩
    rw [Function.comp_apply, (build n A).1 sub, solve n M diag rows recip planar]
    constructor
    · rintro ⟨t, hr, hc, match_pair⟩
      let c := fun i j => if M i j = true then t i j else
        if M j i = true then t j i else 0
      have cs (i j) : c i j = c j i := by
        by_cases hij : M i j = true <;> by_cases hji : M j i = true
        · simpa [c, hij, hji] using match_pair i j hij hji
        all_goals simp [c, hij, hji]
      have occupied (i j) (h : M i j = true) : c i j = t i j := by simp [c, h]
      refine extend_edges hs (fun i => d i = 3) ?_ c cs ?_
      · intro i hi
        change d i ≤ 2
        have := sub i
        omega
      · intro i j k hj hk hj' hk' hne
        by_cases hi : d i = 3
        · have h₁ := (cell i j).mpr ⟨hi, hj⟩
          have h₂ := (cell i k).mpr ⟨hi, hk⟩
          rw [occupied _ _ h₁, occupied _ _ h₂]
          exact hr i j k h₁ h₂ hne
        · have h₁ := (cell j i).mpr ⟨hj'.resolve_left hi, (hs.1 j i).trans hj⟩
          have h₂ := (cell k i).mpr ⟨hk'.resolve_left hi, (hs.1 k i).trans hk⟩
          rw [cs i j, cs i k, occupied _ _ h₁, occupied _ _ h₂]
          exact hc i j k h₁ h₂ hne
    · rintro ⟨c, cs, hc⟩
      refine ⟨c, fun i j k hj hk => hc i j k ((cell _ _).mp hj).2 ((cell _ _).mp hk).2,
        ?_, fun i j _ _ => cs i j⟩
      intro i j k hj hk hne
      rw [cs j i, cs k i]
      exact hc i j k ((hs.1 i j).trans ((cell _ _).mp hj).2)
        ((hs.1 i k).trans ((cell _ _).mp hk).2) hne
  · rw [Function.comp_apply, (build n A).2 sub, reject]
    exact iff_of_false (by decide) (fun h => sub (degree_bound h))

end OMA.R_e_planar_3ec_R1
