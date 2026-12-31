import OMAReductions.R_efx_existence_additive_R2_H2_R1_H2_R1

-- Reduction efx-existence-additive.R2.H2.R1.H2.R1.H1.R2 of step efx-existence-additive.R2.H2.R1.H2.R1.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_efx_existence_additive_R2_H2_R1_H2_R1_H1_R2

open Finset

private lemma draft {m : ℕ} (T : Finset (Fin m)) (N : ℕ) (size : T.card = N)
    (w : Fin N → Fin m → ℕ) :
    ∃ f : Fin N → Fin m, (∀ x, x ∈ T ↔ ∃ t, f t = x) ∧
      Function.Injective f ∧ ∀ t s, t ≤ s → w t (f s) ≤ w t (f t) := by
  induction N generalizing T with
  | zero =>
    exact ⟨Fin.elim0, by simp [card_eq_zero.mp size], fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
  | succ N ih =>
    obtain ⟨x,hx,hbest⟩ := exists_max_image T (w 0) (card_pos.mp (by omega))
    obtain ⟨f,hf,inj,best⟩ := ih (T.erase x) (by rw [card_erase_of_mem hx]; omega)
      (fun t => w t.succ)
    have mem (t : Fin N) := mem_erase.mp ((hf (f t)).mpr ⟨t,rfl⟩)
    refine ⟨Fin.cons x f, ?_, ?_, ?_⟩
    · intro y
      constructor
      · intro hy
        by_cases e : y = x
        · exact ⟨0, by simp [e]⟩
        obtain ⟨t,ht⟩ := (hf y).mp (mem_erase.mpr ⟨e,hy⟩)
        exact ⟨t.succ, by simpa using ht⟩
      · rintro ⟨t,rfl⟩
        cases t using Fin.cases with
        | zero => simpa using hx
        | succ t => simpa using (mem t).2
    · intro t s eq
      cases t using Fin.cases <;> cases s using Fin.cases <;> simp only
        [Fin.cons_zero, Fin.cons_succ] at eq
      · rfl
      · exact ((mem _).1 eq.symm).elim
      · exact ((mem _).1 eq).elim
      · exact congrArg Fin.succ (inj eq)
    · intro t s le
      cases t using Fin.cases with
      | zero =>
        cases s using Fin.cases with
        | zero => exact le_rfl
        | succ s => simpa using hbest _ (mem s).2
      | succ t =>
        cases s using Fin.cases with
        | zero => exact ((Fin.succ_pos t).not_ge le).elim
        | succ s => simpa using best t s (Fin.succ_le_succ_iff.mp le)
-- The two-round obstruction of @minimumnz (the preceding R1) motivates
-- considering positions rather than particular bundles. Here a position
-- may recur arbitrarily often in the word c. All picks are sincere.
--
-- H1 is independent of valuations. Delete positive-rank edges in decreasing
-- order, keeping all zero-rank edges. Each deletion has a nonempty family
-- of remaining perfect matchings containing that edge. At least a 1/n
-- fraction fail at its own position. At termination there is a Hall deficit.
-- H2 only needs instances with this certificate for EVERY word, including
-- those mixing singletons, pairs and several larger bundles.

open scoped Classical in
def H1 : Prop :=
  ∀ (n : ℕ) (P : Equiv.Perm (Fin n) → Fin n → Prop),
    (∀ σ, ∃ j, P σ j) →
    ∃ r : Fin n → Fin n → ℕ,
      (∀ i j k l, 0 < r i j → r i j = r k l → i = k ∧ j = l) ∧
      (∃ A B : Finset (Fin n), n < A.card + B.card ∧ ∀ i ∈ A, ∀ j ∈ B, 0 < r i j) ∧
      ∀ i j, 0 < r i j →
        let F := univ.filter fun σ : Equiv.Perm (Fin n) => σ j = i ∧ ∀ k, r (σ k) k ≤ r i j
        0 < F.card ∧ F.card ≤ n * (@Finset.filter _ (fun σ => P σ j) (fun _ => Classical.propDecidable _) F).card

open scoped Classical in
def H2 : Prop :=
  ∀ (n m : ℕ) (u : Fin n → Fin m → ℕ), 0 < n →
    (∀ i g, 0 < u i g ∧ u i g ≤ Nat.factorial m) →
    (∀ i, Function.Injective (fun A : Finset (Fin m) => ∑ g ∈ A, u i g)) →
    ∀ S : Finset (Fin m), n < S.card → S.card ≤ 2 * n →
    (¬ ∃ a ∈ S, ∃ b ∈ S, ∀ i, (∀ x ∈ S, u i a ≤ u i x) ∨ (∀ x ∈ S, u i b ≤ u i x)) →
    (∀ c : Fin S.card → Fin n,
      let P := fun (σ : Equiv.Perm (Fin n)) (j : Fin n) =>
        ∃ p : Fin S.card ≃ S,
          (∀ t s, t ≤ s → u (σ (c t)) (p s) ≤ u (σ (c t)) (p t)) ∧
          let B := fun k => (univ.filter fun t => c t = k).image fun t => (p t).val
          ∃ k, ∃ g ∈ B k, (∑ x ∈ B j, u (σ j) x) < ∑ x ∈ (B k).erase g, u (σ j) x
      ∃ r : Fin n → Fin n → ℕ,
        (∀ i j k l, 0 < r i j → r i j = r k l → i = k ∧ j = l) ∧
        (∃ A B : Finset (Fin n), n < A.card + B.card ∧ ∀ i ∈ A, ∀ j ∈ B, 0 < r i j) ∧
        ∀ i j, 0 < r i j →
          let F := univ.filter fun σ : Equiv.Perm (Fin n) => σ j = i ∧ ∀ k, r (σ k) k ≤ r i j
          0 < F.card ∧ F.card ≤ n * (@Finset.filter _ (fun σ => P σ j) (fun _ => Classical.propDecidable _) F).card) →
    ∃ B : Fin n → Finset (Fin m),
      (∀ g, g ∈ S ↔ ∃ j, g ∈ B j) ∧
      (∀ g i j, g ∈ B i → g ∈ B j → i = j) ∧
      ∀ i j g, g ∈ B j → (∑ x ∈ (B j).erase g, u i x) ≤ ∑ x ∈ B i, u i x

theorem main : H1 → H2 → OMA.R_efx_existence_additive_R2_H2_R1_H2_R1.H1 := by
  classical
  intro obstruction residual n m u hn hu hd S lt le spread
  by_contra no
  apply no
  apply residual n m u hn hu hd S lt le spread
  intro c P
  refine obstruction n P ?_
  intro σ
  obtain ⟨f,cover,inj,pick⟩ := draft S S.card rfl (fun t => u (σ (c t)))
  let a : Fin S.card → S := fun t => ⟨f t, (cover _).mpr ⟨t,rfl⟩⟩
  have bij : Function.Bijective a := by
    constructor
    · exact fun _ _ e => inj (congrArg Subtype.val e)
    · intro x
      obtain ⟨t,ht⟩ := (cover _).mp x.property
      exact ⟨t,Subtype.ext ht⟩
  let p := Equiv.ofBijective a bij
  let B := fun k => (univ.filter fun t => c t = k).image f
  have mem (k : Fin n) (g : Fin m) : g ∈ B k ↔ ∃ t, c t = k ∧ f t = g := by
    simp [B]
  have bad : ∃ j k, ∃ g ∈ B k, (∑ x ∈ B j, u (σ j) x) <
      ∑ x ∈ (B k).erase g, u (σ j) x := by
    by_contra! good
    apply no
    refine ⟨fun i => B (σ.symm i), ?_, ?_, ?_⟩
    · intro g
      constructor
      · intro hg
        obtain ⟨t,ht⟩ := (cover g).mp hg
        exact ⟨σ (c t), (mem _ g).mpr ⟨t, (σ.symm_apply_apply _).symm,ht⟩⟩
      · rintro ⟨j,hj⟩
        obtain ⟨t,_,ht⟩ := (mem _ g).mp hj
        exact (cover g).mpr ⟨t,ht⟩
    · intro g i j hi hj
      obtain ⟨t,ti,ht⟩ := (mem _ g).mp hi
      obtain ⟨s,sj,hs⟩ := (mem _ g).mp hj
      exact σ.symm.injective (ti.symm.trans ((congrArg c (inj (ht.trans hs.symm))).trans sj))
    · intro i j g hg
      simpa only [Equiv.apply_symm_apply] using good (σ.symm i) (σ.symm j) g hg
  obtain ⟨j,k,g,hg,hlt⟩ := bad
  exact ⟨j,p,pick,k,g,hg,hlt⟩

end OMA.R_efx_existence_additive_R2_H2_R1_H2_R1_H1_R2
