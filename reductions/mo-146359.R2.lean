import OMAStatements.S_mo_146359

-- Reduction mo-146359.R2 of A Product Related to Unrestricted Partitions
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_146359_R2

open Finset OMA.S_mo_146359

-- Each partition contributes its incidence vector over F₂. Pair two
-- partitions and append a tag bit 1 to the sum of the vectors. A list
-- summing to e encodes an odd number of pairs in which each incidence
-- occurs evenly. Its absence is the consistency test for opposite signs.
-- H1 asks for pairings avoiding triangles. H2 permits changing the pairs
-- when eliminating the next odd length. Both are finite at each N.
def H1 : Prop := ∀ N : ℕ,
  let G := (ℕ × ℕ →₀ ZMod 2) × ZMod 2
  let e : G := (0,1)
  let V := fun (n : Fin N) (p : Nat.Partition n.val) =>
    ∑ k ∈ p.parts.toFinset, ((Finsupp.single (k, p.parts.count k) 1, 0) : G)
  let Good := fun (t : ℕ) =>
    ∃ I : ∀ n : Fin N, Nat.Partition n.val → Nat.Partition n.val,
      (∀ n, Function.Involutive (I n)) ∧
      (∀ n, Set.Subsingleton {p | I n p = p}) ∧
      ∀ L : List G, L.length ≤ t →
        (∀ v ∈ L, ∃ n p, I n p ≠ p ∧ v = V n p + V n (I n p) + e) →
        L.sum ≠ e
  Good 3

def H2 : Prop := ∀ N : ℕ,
  let G := (ℕ × ℕ →₀ ZMod 2) × ZMod 2
  let e : G := (0,1)
  let V := fun (n : Fin N) (p : Nat.Partition n.val) =>
    ∑ k ∈ p.parts.toFinset, ((Finsupp.single (k, p.parts.count k) 1, 0) : G)
  let Good := fun (t : ℕ) =>
    ∃ I : ∀ n : Fin N, Nat.Partition n.val → Nat.Partition n.val,
      (∀ n, Function.Involutive (I n)) ∧
      (∀ n, Set.Subsingleton {p | I n p = p}) ∧
      ∀ L : List G, L.length ≤ t →
        (∀ v ∈ L, ∃ n p, I n p ≠ p ∧ v = V n p + V n (I n p) + e) →
        L.sum ≠ e
  ∀ m : ℕ, Good (2*m+3) → Good (2*(m+1)+3)

lemma all_lengths {A G : Type} [Finite A] [AddCommMonoid G] (e : G)
    (P : A → Prop) (S : A → Set G)
    (h : ∀ m : ℕ, ∃ a : A, P a ∧ ∀ L : List G, L.length ≤ 2*m+3 →
      (∀ v ∈ L, v ∈ S a) → L.sum ≠ e) :
    ∃ a : A, P a ∧ ∀ L : List G, (∀ v ∈ L, v ∈ S a) → L.sum ≠ e := by
  classical
  let _ := Fintype.ofFinite A
  by_contra! hn
  have bad (a : A) : ∃ L : List G, P a → (∀ v ∈ L, v ∈ S a) ∧ L.sum = e := by
    by_cases ha : P a
    · obtain ⟨l,hl⟩ := hn a ha
      exact ⟨l,fun _ => hl⟩
    · exact ⟨[],fun hp => (ha hp).elim⟩
  choose L hl using bad
  let m := univ.sup (fun a => (L a).length)
  obtain ⟨a,ha,hw⟩ := h m
  have hm : (L a).length ≤ m :=
    Finset.le_sup (f := fun a => (L a).length) (mem_univ a)
  exact hw (L a) (by omega) (hl a ha).1 (hl a ha).2

lemma separate {G : Type} [AddCommGroup G] [Module (ZMod 2) G]
    (e : G) (S : Set G)
    (h : ∀ L : List G, (∀ v ∈ L, v ∈ S) → L.sum ≠ e) :
    ∃ f : G →ₗ[ZMod 2] ZMod 2, f e = 1 ∧ ∀ v ∈ S, f v = 0 := by
  let W : Submodule (ZMod 2) G := {
    carrier := {x | ∃ L : List G, (∀ v ∈ L, v ∈ S) ∧ L.sum = x}
    zero_mem' := ⟨[],by simp,by simp⟩
    add_mem' := by
      rintro x y ⟨L,hl,rfl⟩ ⟨M,hm,rfl⟩
      refine ⟨L ++ M,?_, List.sum_append⟩
      intro v hv
      exact (List.mem_append.mp hv).elim (hl v) (hm v)
    smul_mem' := by
      intro c x hx
      rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) c with rfl | rfl
      · rw [zero_smul]
        exact ⟨[],by simp,by simp⟩
      · rwa [one_smul] }
  have he : e ∉ W := by
    rintro ⟨L,hl,hs⟩
    exact h L hl hs
  have hm : W.mkQ e ≠ 0 := (Submodule.Quotient.mk_eq_zero W).not.mpr he
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hm
  refine ⟨f.comp W.mkQ,hf,fun v hv => ?_⟩
  have hw : v ∈ W := ⟨[v],by simpa using hv,by simp⟩
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero W).mpr hw,map_zero]

lemma cancel_pairs {A : Type} [Fintype A] (w : A → ℤ)
    (hw : ∀ a, w a = -1 ∨ w a = 1) (I : A → A)
    (hi : Function.Involutive I) (hu : Set.Subsingleton {p | I p = p})
    (hop : ∀ p, I p ≠ p → w p + w (I p) = 0) :
    (∑ p, w p) ∈ ({-1,0,1} : Finset ℤ) := by
  classical
  have h : ∑ p ∈ univ.filter (fun p => I p ≠ p), w p = 0 := by
    apply Finset.sum_involution (fun a _ => I a)
    · exact fun a ha => hop a (mem_filter.mp ha).2
    · exact fun a ha _ => (mem_filter.mp ha).2
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp ha).2 (hi.injective he)⟩
    · exact fun a _ => hi a
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun p => I p ≠ p) w,h,zero_add]
  simp only [not_not]
  by_cases hex : ∃ p, I p = p
  · obtain ⟨p,hp⟩ := hex
    rw [Finset.sum_eq_single p]
    · rcases hw p with he | he <;> simp [he]
    · intro q hq hne
      exact (hne (hu (mem_filter.mp hq).2 hp)).elim
    · simp [hp]
  · push Not at hex
    simp [hex]

lemma sign_add (x y : ZMod 2) :
    (if x+y = 0 then (1 : ℤ) else -1) =
    (if x = 0 then 1 else -1) * (if y = 0 then 1 else -1) := by
  fin_cases x <;> fin_cases y <;> decide

lemma sign_sum {A : Type} (s : Finset A) (u : A → ZMod 2) :
    (if ∑ i ∈ s, u i = 0 then (1 : ℤ) else -1) =
      ∏ i ∈ s, if u i = 0 then 1 else -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,sign_add,ih]

lemma finite_table (h₁ : H1) (h₂ : H2) (N : ℕ) :
    ∃ s : ℕ → ℕ → Bool, ∀ n < N, signedCoefficient s n ∈ ({-1,0,1} : Finset ℤ) := by
  classical
  let G := (ℕ × ℕ →₀ ZMod 2) × ZMod 2
  let e : G := (0,1)
  let b := fun k m : ℕ => ((Finsupp.single (k,m) 1,0) : G)
  let V := fun (n : Fin N) (p : Nat.Partition n.val) =>
    ∑ k ∈ p.parts.toFinset, b k (p.parts.count k)
  let A := ∀ n : Fin N, Nat.Partition n.val → Nat.Partition n.val
  let P := fun I : A => (∀ n, Function.Involutive (I n)) ∧
    (∀ n, Set.Subsingleton {p | I n p = p})
  let S := fun I : A => {v | ∃ n p, I n p ≠ p ∧ v = V n p + V n (I n p) + e}
  have step (m : ℕ) : ∃ I : A, P I ∧ ∀ L : List G, L.length ≤ 2*m+3 →
      (∀ v ∈ L, v ∈ S I) → L.sum ≠ e := by
    induction m with
    | zero =>
      obtain ⟨I,hi,hu,hl⟩ := h₁ N
      exact ⟨I,⟨hi,hu⟩,hl⟩
    | succ m ih =>
      obtain ⟨I,⟨hi,hu⟩,hl⟩ := ih
      obtain ⟨J,hj,hv,hk⟩ := h₂ N m ⟨I,hi,hu,hl⟩
      exact ⟨J,⟨hj,hv⟩,hk⟩
  obtain ⟨I,⟨hi,hu⟩,hl⟩ := all_lengths e P S step
  obtain ⟨f,he,hz⟩ := separate e (S I) hl
  let s := fun k m => decide (f (b k m) = 0)
  refine ⟨s,fun n hn => ?_⟩
  let j : Fin N := ⟨n,hn⟩
  let w := fun p : Nat.Partition n => if f (V j p) = 0 then (1 : ℤ) else -1
  have key : signedCoefficient s n = ∑ p, w p := by
    apply Finset.sum_congr rfl
    intro p _
    simp only [w,V,map_sum,sign_sum,s,decide_eq_true_eq]
  rw [key]
  refine cancel_pairs w (fun p => by unfold w; split <;> simp) (I j) (hi j) (hu j) ?_
  intro p hp
  have hh := hz (V j p + V j (I j p) + e) ⟨j,p,hp,rfl⟩
  rw [map_add,map_add,he] at hh
  have opposite : ∀ x y : ZMod 2, x+y+1 = 0 →
      (if x = 0 then (1 : ℤ) else -1) + (if y = 0 then (1 : ℤ) else -1) = 0 := by
    decide
  exact opposite _ _ hh

-- Compactness argument adapted from the first reduction by @QYshen-0521.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-146359.R1.lean
lemma globalize
    (h : ∀ N : ℕ, ∃ s : ℕ → ℕ → Bool, ∀ n < N,
      signedCoefficient s n ∈ ({-1, 0, 1} : Finset ℤ)) :
    ∃ s : ℕ → ℕ → Bool, ∀ n, signedCoefficient s n ∈ ({-1, 0, 1} : Finset ℤ) := by
  let T (n : ℕ) : Set (ℕ → ℕ → Bool) :=
    {s | signedCoefficient s n ∈ ({-1, 0, 1} : Finset ℤ)}
  have tc (n : ℕ) : IsClosed (T n) := by
    have hf : Continuous (fun s => signedCoefficient s n) := by
      unfold signedCoefficient
      apply continuous_finsetSum
      intro p _
      apply continuous_finsetProd
      intro k _
      exact (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℤ) else -1)).comp
        ((continuous_apply _).comp (continuous_apply k))
    exact (isClosed_discrete (↑({-1,0,1} : Finset ℤ) : Set ℤ)).preimage hf
  let t (N : ℕ) := ⋂ n < N, T n
  have htd (N : ℕ) : t (N+1) ⊆ t N := by
    intro s hs
    simp only [t, Set.mem_iInter] at *
    exact fun n hn => hs n (by omega)
  have htn (N : ℕ) : (t N).Nonempty := by
    simpa [t, Set.nonempty_def, T] using h N
  have htc (N : ℕ) : IsClosed (t N) :=
    isClosed_iInter fun n => isClosed_iInter fun _ => tc n
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t htd htn (htc 0).isCompact htc
  simp only [t, T, Set.mem_iInter, Set.mem_ofPred_eq] at hs
  exact ⟨s, fun n => hs (n+1) n (by omega)⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_146359.main := by
  exact fun h₁ h₂ => globalize (finite_table h₁ h₂)

end OMA.R_mo_146359_R2
