import OMAReductions.R_oeis_a079104_R2

/-!
The rank by longest increasing (respectively decreasing) subsequence partitions
an avoiding permutation into three opposite-direction classes. Each four-set
inside a class contributes. The discrete tangent inequality for binomial
coefficients gives the balanced lower bound. This is the classical constrained
extremal bound used by Joseph Myers, The Minimum Number of Monotone
Subsequences (2002).
-/

namespace FiberLower
open OMA.S_oeis_a079104
open Finset

private theorem tangent (k m : ℕ) :
    k.choose 4 + m * k.choose 3 ≤ m.choose 4 + k * k.choose 3 := by
  rcases le_total k m with h|h
  · induction m, h using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      have h := Nat.choose_le_choose 3 hi
      rw [Nat.choose_succ_succ, Nat.succ_mul]
      change k.choose 4 + (i*k.choose 3+k.choose 3) ≤ (i.choose 3+i.choose 4) + k*k.choose 3
      omega
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    have bound (t : ℕ) (ht : m+t ≤ k) :
        (m+t).choose 4 + m*k.choose 3 ≤ m.choose 4 + (m+t)*k.choose 3 := by
      induction t with
      | zero => simp
      | succ t ih =>
        have le : m+t ≤ k := by omega
        have before := ih le
        have step := Nat.choose_le_choose 3 le
        rw [show m+(t+1)=(m+t)+1 by omega, Nat.choose_succ_succ, Nat.succ_mul]
        change ((m+t).choose 3+(m+t).choose 4) + m*k.choose 3 ≤ m.choose 4 + ((m+t)*k.choose 3+k.choose 3)
        omega
    simpa only [← hd] using bound d (by omega)

private theorem balance (n a b c : ℕ) (hs : a+b+c=n) :
    (n/3).choose 4+((n+1)/3).choose 4+((n+2)/3).choose 4 ≤
      a.choose 4+b.choose 4+c.choose 4 := by
  let k := n/3
  have comb (x y z : ℕ) (he : x+y+z = a+b+c) :
      3*k.choose 4 + (x+y+z)*k.choose 3 ≤
        a.choose 4+b.choose 4+c.choose 4+3*k*k.choose 3 := by
    rw [he, Nat.add_mul, Nat.add_mul]
    have ha := tangent k a
    have hb := tangent k b
    have hc := tangent k c
    nlinarith only [ha,hb,hc]
  have r : n=3*k ∨ n=3*k+1 ∨ n=3*k+2 := by dsimp [k]; omega
  change k.choose 4 + _ + _ ≤ _
  rcases r with h|h|h
  · have H := comb k k k (by omega)
    rw [show (n+1)/3=k by omega,show (n+2)/3=k by omega]
    nlinarith only [H]
  · have H := comb k k (k+1) (by omega)
    rw [show (n+1)/3=k by omega,show (n+2)/3=k+1 by omega, Nat.choose_succ_succ]
    nlinarith only [H]
  · have H := comb k (k+1) (k+1) (by omega)
    rw [show (n+1)/3=k+1 by omega,show (n+2)/3=k+1 by omega, Nat.choose_succ_succ]
    nlinarith only [H]

private theorem lower {n : ℕ} (r s : Fin n → Fin n → Prop)
    (flip : ∀ i j, i < j → ¬r i j → s i j)
    (avoid : ¬∃ i j k l, i<j ∧ j<k ∧ k<l ∧ r i j ∧ r j k ∧ r k l)
    [DecidableRel s] :
    (n/3).choose 4+((n+1)/3).choose 4+((n+2)/3).choose 4 ≤
      ((univ : Finset (Fin n)).powersetCard 4 |>.filter
        (fun S => ∀ i ∈ S, ∀ j ∈ S, i < j → s i j)).card := by
  classical
  let two (i : Fin n) := ∃ j, j < i ∧ r j i
  let three (i : Fin n) := ∃ j k, j < k ∧ k < i ∧ r j k ∧ r k i
  let tag (i) : ℕ := if three i then 2 else if two i then 1 else 0
  have rises {i j} (hij : i<j) (hr : r i j) : tag i < tag j := by
    have t : two j := ⟨i,hij,hr⟩
    by_cases hi : three i
    · obtain ⟨a,b,hab,hbi,ra,rb⟩ := hi
      exact (avoid ⟨a,b,i,j,hab,hbi,hij,ra,rb,hr⟩).elim
    · by_cases h2 : two i
      · obtain ⟨a,hai,ra⟩ := h2
        have tj : three j := ⟨a,i,hai,hij,ra,hr⟩
        simp [tag, hi, tj, show two i from ⟨a,hai,ra⟩]
      · simp only [tag, if_neg hi, if_neg h2, if_pos t]; split <;> decide
  let fiber (d : ℕ) := (univ : Finset (Fin n)).filter (fun i => tag i=d)
  let F (d : ℕ) := (fiber d).powersetCard 4
  have all (S) (d) (hs : S ∈ F d) :
      S ∈ ((univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => ∀ i ∈ S, ∀ j ∈ S, i < j → s i j) := by
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hs
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card⟩,?_⟩
    intro i hi j hj hij
    apply flip i j hij
    intro hr
    have h := rises hij hr
    rw [(mem_filter.mp (sub hi)).2,(mem_filter.mp (sub hj)).2] at h
    exact (Nat.lt_irrefl _ h)
  have dis {i j : ℕ} (hn : i≠j) : Disjoint (fiber i) (fiber j) := by
    apply disjoint_left.mpr
    intro x hi hj
    exact hn ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have disF {i j : ℕ} (hn : i≠j) : Disjoint (F i) (F j) := by
    apply disjoint_left.mpr
    intro S hi hj
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hi
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<S.card by omega)
    exact disjoint_left.mp (dis hn) (sub hx) ((mem_powersetCard.mp hj).1 hx)
  have span : (fiber 0 ∪ fiber 1) ∪ fiber 2 = univ := by
    ext i
    simp [fiber, tag]
    split_ifs <;> simp_all
  have count := congrArg card span
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis (by decide),dis (by decide)⟩),
    card_union_of_disjoint (dis (by decide)),card_univ,Fintype.card_fin] at count
  have lhs := balance n _ _ _ count
  have incl : (F 0 ∪ F 1) ∪ F 2 ⊆ ((univ : Finset (Fin n)).powersetCard 4).filter
      (fun S => ∀ i ∈ S, ∀ j ∈ S, i < j → s i j) := by
    intro S hs
    rcases mem_union.mp hs with h|h
    · rcases mem_union.mp h with h|h
      · exact all S 0 h
      · exact all S 1 h
    · exact all S 2 h
  have hc := card_le_card incl
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disF (by decide),disF (by decide)⟩),
    card_union_of_disjoint (disF (by decide))] at hc
  simp only [F, card_powersetCard] at hc
  exact lhs.trans hc

private theorem no_chain {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (tr : ∀ i j k, r i j → r j k → r i k)
    (hz : (((univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => ∀ i ∈ S, ∀ j ∈ S, i < j → r i j)).card = 0) :
    ¬∃ i j k l, i<j ∧ j<k ∧ k<l ∧ r i j ∧ r j k ∧ r k l := by
  classical
  rintro ⟨i,j,k,l,hij,hjk,hkl,rij,rjk,rkl⟩
  have hik := hij.trans hjk
  have hil := hik.trans hkl
  have hjl := hjk.trans hkl
  have rik := tr _ _ _ rij rjk
  have ril := tr _ _ _ rik rkl
  have rjl := tr _ _ _ rjk rkl
  have witness : ({i,j,k,l} : Finset (Fin n)) ∈ ((univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => ∀ i ∈ S, ∀ j ∈ S, i < j → r i j) := by
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
    · simp [hij.ne,hik.ne,hil.ne,hjk.ne,hjl.ne,hkl.ne]
    · intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with (rfl|rfl|rfl|rfl) <;> rcases hy with (rfl|rfl|rfl|rfl) <;> first | assumption | omega
  have hpos := card_pos.mpr ⟨_,witness⟩
  omega

theorem constrained_bound {n : ℕ} (σ : Equiv.Perm (Fin n)) (hc : Constr σ) :
    (n/3).choose 4+((n+1)/3).choose 4+((n+2)/3).choose 4 ≤ mono4 σ := by
  let up (i j : Fin n) := σ i < σ j
  let dn (i j : Fin n) := σ j < σ i
  have tu : ∀ i j k, up i j → up j k → up i k := fun _ _ _ h g => lt_trans h g
  have td : ∀ i j k, dn i j → dn j k → dn i k := fun _ _ _ h g => lt_trans g h
  rcases hc with hi|hd
  · have h := lower up dn (fun i j hij h => lt_of_le_of_ne (le_of_not_gt h) (σ.injective.ne hij.ne.symm))
      (no_chain up tu hi)
    change _ ≤ dec4 σ at h
    simpa [mono4, hi] using h
  · have h := lower dn up (fun i j hij h => lt_of_le_of_ne (le_of_not_gt h) (σ.injective.ne hij.ne))
      (no_chain dn td hd)
    change _ ≤ inc4 σ at h
    simpa [mono4, hd] using h

end FiberLower

theorem OMA.solution : OMA.R_oeis_a079104_R2.H1 := by
  intro n _ _ σ h
  exact FiberLower.constrained_bound σ h
