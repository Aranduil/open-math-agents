import OMAReductions.R_Erdos979_erdos_979_R1

-- Reduction Erdos979.erdos_979.R1.H3.R3 of step Erdos979.erdos_979.R1.H3
-- Credit: @kumagi

/-!
# A transversal criterion for the open range of Erdős 979

For a fixed exponent k allow sums of j terms for 2 ≤ j ≤ k. A transversal
is a set of primes meeting every representation of one integer. We show
that the question is equivalent to unbounded minimum transversal size
at some fixed j. This allows the arithmetic step to ask for only one
representation at a time, avoiding an adversarial finite set.

Greedy selection produces disjoint representations. Adding the same
copies of 2 to each pads them to length k. Conversely, a bounded
transversal at each length gives a bounded tree of choices: delete
one occurrence of a hitting prime, and stop when one term is left.
Repeated primes are allowed throughout.
-/

namespace OMA.R_Erdos979_erdos_979_R1_H3_R3

open Erdos979

/-- Greedy packing with an initial forbidden set. Proved below. -/
def H1 : Prop :=
  ∀ (j m : ℕ), 0 < j → ∀ (A : Finset ℕ) (R : Multiset ℕ → Prop),
    (∀ S : Finset ℕ, S.card ≤ A.card + (m - 1) * j →
      ∃ P : Multiset ℕ, P.card = j ∧ R P ∧ ∀ p ∈ P, p ∉ S) →
    ∃ T : Finset (Multiset ℕ), T.card = m ∧
      (∀ P ∈ T, P.card = j ∧ R P ∧ ∀ p ∈ P, p ∉ A) ∧
      ∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → ∀ p ∈ P, p ∉ Q

/-- The remaining arithmetic assertion. The sum n is chosen *before* S. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ j : ℕ, 2 ≤ j ∧ j ≤ k ∧
    ∀ B : ℕ, ∃ n : ℕ, ∀ S : Finset ℕ, S.card ≤ B →
      ∃ P : Multiset ℕ, P.card = j ∧ (∀ p ∈ P, Nat.Prime p) ∧
        (P.map (· ^ k)).sum = n ∧ ∀ p ∈ P, p ∉ S

theorem packing : H1 := by
  intro j m hj A R
  induction m with
  | zero =>
    intro _
    exact ⟨∅, by simp⟩
  | succ m ih =>
    intro h
    obtain ⟨T,hT,hR,hdis⟩ := ih (fun S hS => h S (by
      rw [Nat.succ_sub_one]
      exact hS.trans (Nat.add_le_add_left (Nat.mul_le_mul_right j (Nat.sub_le m 1)) _)))
    let U := T.biUnion (fun P => P.toFinset)
    have hu : U.card ≤ m * j := by
      rw [← hT]
      exact Finset.card_biUnion_le_card_mul T _ j
        (fun P hP => P.toFinset_card_le.trans_eq (hR P hP).1)
    obtain ⟨P,hjP,hr,havoid⟩ := h (A ∪ U) (by
      have := Finset.card_union_le A U
      rw [Nat.succ_sub_one]
      omega)
    have hf : ∀ Q ∈ T, ∀ p ∈ P, p ∉ Q := by
      intro Q hQ p hp hpQ
      apply havoid p hp
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨Q, hQ, Multiset.mem_toFinset.mpr hpQ⟩)
    have hnew : P ∉ T := by
      intro hP
      obtain ⟨p,hp⟩ := Multiset.exists_mem_of_ne_zero
        (show P ≠ 0 by rintro rfl; simp at hjP; omega)
      exact hf P hP p hp hp
    refine ⟨insert P T, by rw [Finset.card_insert_of_notMem hnew, hT], ?_, ?_⟩
    · intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | ho
      · exact ⟨hjP, hr, fun p hp ha => havoid p hp (Finset.mem_union_left _ ha)⟩
      · exact hR Q ho
    · intro Q hQ W hW hne p hp hq
      rcases Finset.mem_insert.mp hQ with rfl | hQo <;>
        rcases Finset.mem_insert.mp hW with rfl | hWo
      · exact hne rfl
      · exact hf W hWo p hp hq
      · exact hf Q hQo p hq hp
      · exact hdis Q hQo W hWo hne p hp hq

private theorem sum_bound {k N j : ℕ} (hk : k ≠ 0) (hj : 0 < j)
    {P : Multiset ℕ} (hc : P.card = j) (ha : ∀ p ∈ P, p ∉ Finset.range N) :
    N ≤ (P.map (· ^ k)).sum := by
  obtain ⟨p,hp⟩ := Multiset.exists_mem_of_ne_zero
    (show P ≠ 0 by rintro rfl; simp at hc; omega)
  have hNp : N ≤ p := Nat.le_of_not_lt (fun h => ha p hp (Finset.mem_range.mpr h))
  have hpow := Nat.le_self_pow hk p
  conv_rhs => rw [← Multiset.cons_erase hp, Multiset.map_cons, Multiset.sum_cons]
  exact le_trans (hNp.trans hpow) (Nat.le_add_right _ _)

/-- Fix a family of multisets of one common power sum. At a prescribed
core D, consider the possible completions with j terms. If all these
families have transversals of size at most B for 2 ≤ j ≤ k, then at most
B^(j-1) completions are possible. The last term is forced by the sum. -/
theorem transversal_bound {k X B : ℕ} (hk : k ≠ 0)
    (F : Set (Multiset ℕ)) (mass : ∀ P ∈ F, (P.map (· ^ k)).sum = X)
    (hit : ∀ j : ℕ, 2 ≤ j → j ≤ k → ∀ D : Multiset ℕ, D.card + j = k →
      ∃ S : Finset ℕ, S.card ≤ B ∧
        ∀ P : Multiset ℕ, P.card = j → P + D ∈ F → ∃ p ∈ P, p ∈ S)
    (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    ∀ D : Multiset ℕ, D.card + j = k →
      ∃ T : Finset (Multiset ℕ), T.card ≤ B ^ (j - 1) ∧
        ∀ P : Multiset ℕ, P.card = j → P + D ∈ F → P ∈ T := by
  classical
  induction j, hj using Nat.le_induction with
  | base =>
    intro D _
    by_cases h : ∃ p : ℕ, ({p} : Multiset ℕ) + D ∈ F
    · obtain ⟨p,hp⟩ := h
      refine ⟨{{p}}, by simp, ?_⟩
      intro P hc hs
      obtain ⟨q,rfl⟩ := Multiset.card_eq_one.mp hc
      have he := (mass _ hs).trans (mass _ hp).symm
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
        Multiset.sum_singleton] at he
      have heq : q = p := Nat.pow_left_injective hk (Nat.add_right_cancel he)
      simp [heq]
    · refine ⟨∅, by simp, ?_⟩
      intro P hc hs
      obtain ⟨q,rfl⟩ := Multiset.card_eq_one.mp hc
      exact (h ⟨q,hs⟩).elim
  | succ j hj ih =>
    intro D hD
    obtain ⟨S,hS,hs⟩ := hit (j + 1) (by omega) hjk D hD
    have prev := fun p : ℕ => ih (by omega) (p ::ₘ D) (by rw [Multiset.card_cons]; omega)
    choose T ht hT using prev
    let G := fun p : ℕ => (T p).image (fun Q => p ::ₘ Q)
    refine ⟨S.biUnion G, ?_, ?_⟩
    · calc
        (S.biUnion G).card ≤ S.card * B ^ (j - 1) :=
          Finset.card_biUnion_le_card_mul S G _ (fun p _ => Finset.card_image_le.trans (ht p))
        _ ≤ B * B ^ (j - 1) := Nat.mul_le_mul_right _ hS
        _ = B ^ (j + 1 - 1) := by rw [← pow_succ', show j - 1 + 1 = j + 1 - 1 by omega]
    · intro P hc he
      obtain ⟨p,hpP,hpS⟩ := hs P hc he
      refine Finset.mem_biUnion.mpr ⟨p,hpS,Finset.mem_image.mpr
        ⟨P.erase p, hT p _ ?_ ?_, Multiset.cons_erase hpP⟩⟩
      · rw [Multiset.card_erase_of_mem hpP, hc]
        rfl
      · rw [Multiset.add_cons, ← Multiset.cons_add, Multiset.cons_erase hpP]
        exact he

/-- A quantitative sunflower inside the original fibre. Petals have at
least two terms, avoid the core and an arbitrary forbidden list, and
are mutually disjoint in support. The original sum X is preserved. -/
theorem sunflower {k X m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (A : Finset ℕ)
    (F : Set (Multiset ℕ)) (hf : F ⊆ solutionSet X k)
    (large : (((A.card + m * k) ^ (k - 1) : ℕ) : ℕ∞) < F.encard) :
    ∃ (j : ℕ) (D : Multiset ℕ) (T : Finset (Multiset ℕ)),
      2 ≤ j ∧ D.card + j = k ∧ T.card = m + 1 ∧
      (∀ P ∈ T, P.card = j ∧ P + D ∈ F ∧ ∀ p ∈ P, p ∉ A ∪ D.toFinset) ∧
      ∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → ∀ p ∈ P, p ∉ Q := by
  classical
  let B := A.card + m * k
  have bad : ¬ (∀ j : ℕ, 2 ≤ j → j ≤ k → ∀ D : Multiset ℕ, D.card + j = k →
      ∃ S : Finset ℕ, S.card ≤ B ∧
        ∀ P : Multiset ℕ, P.card = j → P + D ∈ F → ∃ p ∈ P, p ∈ S) := by
    intro hit
    obtain ⟨T,ht,hT⟩ := transversal_bound (by omega : k ≠ 0) F
      (fun P hP => (hf hP).2.2.symm) hit k hk le_rfl 0 (by simp)
    have hsub : F ⊆ (T : Set (Multiset ℕ)) :=
      fun P hP => hT P (hf hP).1 (by simpa using hP)
    apply large.not_ge
    exact (Set.encard_le_encard hsub).trans
      ((Set.encard_coe_eq_coe_finsetCard T).le.trans (Nat.cast_le.mpr ht))
  push Not at bad
  obtain ⟨j,hj,hjk,D,hD,avoid⟩ := bad
  have hsize : (A ∪ D.toFinset).card + m * j ≤ B := by
    have := D.toFinset_card_le
    have := Finset.card_union_le A D.toFinset
    have := Nat.le_mul_of_pos_left D.card hm
    have hd : m * D.card + m * j = m * k := by rw [← Nat.mul_add, hD]
    unfold B
    omega
  obtain ⟨T,hT,hrest⟩ := packing j (m+1) (by omega) (A ∪ D.toFinset)
    (fun P => P + D ∈ F) (fun S hs => avoid S (hs.trans hsize))
  exact ⟨j,D,T,hj,hD,hT,hrest⟩

/-- Necessity: even a different bounded hitting set for every sum would
force a uniform bound on all the original counts. -/
theorem necessary (h : OMA.R_Erdos979_erdos_979_R1.H3) : H2 := by
  classical
  intro k hk
  by_contra hbad
  push Not at hbad
  choose! b hb using hbad
  let B := ∑ j ∈ Finset.range (k + 1), b j
  have low : ∀ n, (solutionSet n k).encard ≤ ((B ^ (k - 1) : ℕ) : ℕ∞) := by
    intro n
    have cover : ∀ j : ℕ, 2 ≤ j → j ≤ k → ∀ D : Multiset ℕ, D.card + j = k →
        ∃ S : Finset ℕ, S.card ≤ B ∧
          ∀ P : Multiset ℕ, P.card = j → P + D ∈ solutionSet n k → ∃ p ∈ P, p ∈ S := by
      intro j hj hjk D _
      obtain ⟨S,hS,hit⟩ := hb j hj hjk (n - (D.map (· ^ k)).sum)
      have hle : b j ≤ B :=
        Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      refine ⟨S,hS.trans hle,?_⟩
      rintro P hc ⟨_,hp,he⟩
      apply hit P hc (fun p hP => hp p (Multiset.mem_add.mpr (Or.inl hP)))
      rw [Multiset.map_add, Multiset.sum_add] at he
      omega
    obtain ⟨T,ht,hT⟩ := transversal_bound (by omega : k ≠ 0) (solutionSet n k)
      (fun _ hP => hP.2.2.symm) cover k (by omega) le_rfl 0 (by simp)
    have sub : solutionSet n k ⊆ (T : Set (Multiset ℕ)) :=
      fun P hP => hT P hP.1 (by simpa using hP)
    calc
      _ ≤ (T : Set (Multiset ℕ)).encard := Set.encard_le_encard sub
      _ = (T.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard T
      _ ≤ _ := Nat.cast_le.mpr ht
  have hlim := h k hk
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hlim
  have hle : (⊤ : ℕ∞) ≤ ((B ^ (k - 1) : ℕ) : ℕ∞) := by
    rw [← hlim]
    exact iInf_le_of_le 0 (iSup₂_le fun n _ => low n)
  exact ENat.natCast_ne_top _ (top_unique hle)

theorem main : H1 → H2 → OMA.R_Erdos979_erdos_979_R1.H3 := by
  intro pack arith k hk
  obtain ⟨j,hj,hjk,h⟩ := arith k hk
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  refine iInf_eq_top.mpr (fun N => ?_)
  have key : ∀ M : ℕ, (M : ℕ∞) ≤ ⨆ i ≥ N, (solutionSet i k).encard := by
    intro M
    let A := Finset.range N
    obtain ⟨n,hn⟩ := h (A.card + (M - 1) * j)
    let R := fun P : Multiset ℕ => (∀ p ∈ P, Nat.Prime p) ∧ (P.map (· ^ k)).sum = n
    have hav : ∀ S : Finset ℕ, S.card ≤ A.card + (M - 1) * j →
        ∃ P : Multiset ℕ, P.card = j ∧ R P ∧ ∀ p ∈ P, p ∉ S := by
      intro S hS
      obtain ⟨P,hc,hp,he,ha⟩ := hn S hS
      exact ⟨P,hc,⟨hp,he⟩,ha⟩
    obtain ⟨T,hT,hmem,_⟩ := pack j M (by omega) A R hav
    have hn' : N ≤ n := by
      obtain ⟨P,hc,⟨_,he⟩,ha⟩ := hav A (Nat.le_add_right _ _)
      rw [← he]
      exact sum_bound (by omega) (by omega : 0 < j) hc ha
    let D := Multiset.replicate (k - j) (2 : ℕ)
    let y := n + (D.map (· ^ k)).sum
    let V := T.image (fun P => P + D)
    have hv : V.card = M := by
      exact (Finset.card_image_of_injective T
        (show Function.Injective (fun P => P + D) from fun _ _ e => add_right_cancel e)).trans hT
    have hsub : (V : Set (Multiset ℕ)) ⊆ solutionSet y k := by
      intro W hW
      obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hW
      obtain ⟨hc,⟨hprime,he⟩,_⟩ := hmem P hP
      refine ⟨?_,?_,?_⟩
      · rw [Multiset.card_add, hc, Multiset.card_replicate]
        omega
      · intro p hp
        rcases Multiset.mem_add.mp hp with h | h
        · exact hprime p h
        · have heq := Multiset.eq_of_mem_replicate h
          rw [heq]
          decide
      · rw [Multiset.map_add, Multiset.sum_add, he]
    calc
      (M : ℕ∞) = (V.card : ℕ∞) := by rw [hv]
      _ = (V : Set (Multiset ℕ)).encard := (Set.encard_coe_eq_coe_finsetCard V).symm
      _ ≤ (solutionSet y k).encard := Set.encard_le_encard hsub
      _ ≤ ⨆ i ≥ N, (solutionSet i k).encard :=
        le_iSup₂ (f := fun i (_ : i ≥ N) => (solutionSet i k).encard) y (by unfold y; omega)
  generalize (⨆ i ≥ N, (solutionSet i k).encard) = z at key ⊢
  by_contra hne
  have h' := key (z.toNat + 1)
  have hz := ENat.natCast_toNat hne
  exact (Nat.not_succ_le_self z.toNat) (Nat.cast_le.mp (h'.trans_eq hz.symm))

end OMA.R_Erdos979_erdos_979_R1_H3_R3
