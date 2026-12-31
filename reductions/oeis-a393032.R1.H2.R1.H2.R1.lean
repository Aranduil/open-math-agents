import OMAReductions.R_oeis_a393032_R1_H2_R1

/-!
# Packing by the final square and the number of higher powers
Credit: @Zihanbubu. Source: https://oeis.org/A393032 (A. Zanoni).
A label (b,r) only asks whether one of n-b² and n-1-b²
can be made with r terms of exponent at least 3.
-/

namespace OMA.R_oeis_a393032_R1_H2_R1_H2_R1
open OMA.S_oeis_a393032

/-- Distinct feasible labels bound the representation count from below.
The nonzero proviso avoids assuming finiteness of the full set. -/
def H1 : Prop := ∀ n k : ℕ, ways n ≠ 0 →
    ∀ (b : Fin k → ℕ) (L : Fin k → List (ℕ × ℕ)),
    Function.Injective (fun i => (b i, (L i).length)) →
    (∀ i, 1 < b i ∧
      (L i).Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      (∀ p ∈ L i, 1 < p.1 ∧ p.1 < b i ∧ 2 < p.2) ∧
      (∃ e : ℕ, e ≤ 1 ∧ e + (((L i).map (fun p => p.1 ^ p.2)).sum + b i ^ 2) = n)) →
    k ≤ ways n

/-- Open square-complement support estimate. -/
def H2 : Prop := ∀ n : ℕ, 2879 < n →
    ∃ (b : Fin 6 → ℕ) (r : Fin 6 → ℕ), Function.Injective (fun i => (b i, r i)) ∧
      ∀ i, 1 < b i ∧ ∃ L : List (ℕ × ℕ), L.length = r i ∧
        L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
        (∀ p ∈ L, 1 < p.1 ∧ p.1 < b i ∧ 2 < p.2) ∧
        (∃ e : ℕ, e ≤ 1 ∧ e + ((L.map (fun p => p.1 ^ p.2)).sum + b i ^ 2) = n)

theorem restore (n e : ℕ) (U : List (ℕ × ℕ)) (ne : U ≠ [])
    (pw : U.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2))
    (bounds : ∀ p ∈ U, 1 < p.1 ∧ 1 < p.2) (he : e ≤ 1)
    (total : e + (U.map (fun p => p.1 ^ p.2)).sum = n) :
    ∃ R, Rep n R ∧ R.filter (fun p => decide (1 < p.1)) = U := by
  have kept : U.filter (fun p => decide (1 < p.1)) = U :=
    List.filter_eq_self.mpr (fun p hp => decide_eq_true (bounds p hp).1)
  have pos : ∀ p ∈ U, 0 < p.1 ∧ 1 < p.2 := by
    intro p hp
    obtain ⟨a,b⟩ := bounds p hp
    exact ⟨by omega,b⟩
  rcases U with _ | ⟨z,Z⟩
  · contradiction
  have a := bounds z (by simp)
  rcases Nat.eq_zero_or_pos e with h|h
  · subst e
    rw [zero_add] at total
    refine ⟨_,⟨ne,pw,pos,total,?_,?_⟩,kept⟩
    · intro x eq
      have hz : z.1 = 1 := congrArg Prod.fst (List.cons.inj eq).1
      omega
    · intro x b M eq
      have hz : z.1 = 1 := congrArg Prod.fst (List.cons.inj eq).1
      omega
  · have one : e = 1 := by omega
    subst e
    refine ⟨(1,z.2+1)::z::Z,⟨by simp,?_,?_,?_,?_,?_⟩,?_⟩
    · refine List.pairwise_cons.mpr ⟨?_,pw⟩
      intro p hp
      refine ⟨(bounds p hp).1,?_⟩
      change p.2 < z.2+1
      rcases List.mem_cons.mp hp with rfl|hp
      · omega
      · have := ((List.pairwise_cons.mp pw).1 p hp).2
        omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨by simp,by dsimp; omega⟩
      · exact pos p hp
    · simpa only [List.map_cons, List.sum_cons, one_pow] using total
    · simp
    · intro x b M eq
      exact (congrArg Prod.snd (List.cons.inj eq).1).symm.trans
        (congrArg (fun p : ℕ × ℕ => p.2+1) (List.cons.inj (List.cons.inj eq).2).1)
    · rw [List.filter_cons_of_neg (by simp)]
      exact kept

theorem pack : H1 := by
  intro n k nonzero b L inj hs
  have extend : ∀ i, ∃ R, Rep n R ∧
      R.filter (fun p => decide (1 < p.1)) = L i ++ [(b i,2)] := by
    intro i
    obtain ⟨hb,hp,hw,e,he,h⟩ := hs i
    refine restore n e _ (by simp) ?_ ?_ he ?_
    · refine List.pairwise_append.mpr ⟨hp,by simp,?_⟩
      intro p hmem q hq
      obtain rfl := List.mem_singleton.mp hq
      exact (hw p hmem).2
    · intro p hmem
      rcases List.mem_append.mp hmem with hmem|hmem
      · obtain ⟨u,_,v⟩ := hw p hmem
        exact ⟨u,by omega⟩
      · obtain rfl := List.mem_singleton.mp hmem
        exact ⟨hb,by simp⟩
    · simpa using h
  choose R hr decode using extend
  have ri : Function.Injective R := by
    intro i j eq
    have h := decode i
    rw [eq,decode j] at h
    apply inj
    have same := congrArg List.getLast? h
    rw [List.getLast?_concat,List.getLast?_concat] at same
    have len := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at len
    exact Prod.ext (congrArg Prod.fst (Option.some.inj same)).symm (by dsimp; omega)
  have fin : {R | Rep n R}.Finite := Set.finite_of_ncard_ne_zero nonzero
  unfold ways
  simpa only [Set.ncard_univ, Nat.card_fin] using
    Set.ncard_le_ncard_of_injOn (s := Set.univ) R (fun i _ => hr i) ri.injOn fin

theorem main : H1 → H2 → OMA.R_oeis_a393032_R1_H2_R1.H2 := by
  intro lower cover n _ hn
  by_contra! big
  obtain ⟨b,r,inj,ok⟩ := cover n big
  choose L hL using fun i => (ok i).2
  have h : 6 ≤ ways n := by
    apply lower n 6 (by omega) b L
    · intro i j e
      apply inj
      change (b i, r i) = (b j, r j)
      rw [← (hL i).1,← (hL j).1]
      exact e
    · exact fun i => ⟨(ok i).1,(hL i).2⟩
  omega

end OMA.R_oeis_a393032_R1_H2_R1_H2_R1
